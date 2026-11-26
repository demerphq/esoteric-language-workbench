import Std

/-!
An elaborated semantic kernel for ordinary Perl package-scalar `local` and
cooperative suspension. This is not a parser or a full Perl interpreter.
Locations are logical identities, not C pointers or reference counts.
-/

namespace PerlLocal

abbrev Name := String
abbrev Loc := Nat
abbrev Register := Nat

inductive Value where
  | undef
  | integer (value : Int)
  | bytes (value : String)
  | reference (location : Loc)
  deriving DecidableEq, Repr

abbrev Store := Loc → Value
abbrev Base := Name → Loc
abbrev Env := List (Name × Loc)

def write (store : Store) (location : Loc) (value : Value) : Store :=
  fun query => if query = location then value else store query

def resolve (base : Base) : Env → Name → Loc
  | [], name => base name
  | (key, location) :: tail, name =>
      if key = name then location else resolve base tail name

structure Memory where
  store : Store
  next : Loc

inductive Exit where
  | normal
  | thrown (value : Value)
  | cancelled
  deriving DecidableEq, Repr

inductive Phase where
  | running
  | waiting
  | unwinding (reason : Exit)
  | done (reason : Exit)
  deriving DecidableEq, Repr

inductive Command where
  | observe (name : Name)
  | assign (name : Name) (value : Value)
  | capture (register : Register) (name : Name)
  | observeRef (register : Register)
  | assignRef (register : Register) (value : Value)
  | localize (name : Name) (value : Value) (body : List Command)
  | call (body : List Command)
  | yieldNow
  | raise (value : Value)
  deriving Repr

structure Frame where
  savedEnv : Env
  continuation : List Command

structure Task where
  env : Env := []
  code : List Command := []
  frames : List Frame := []
  refs : Register → Option Loc := fun _ => none
  observations : List Value := []
  phase : Phase := .running

def lookup (base : Base) (task : Task) (name : Name) : Loc :=
  resolve base task.env name

def observe (base : Base) (memory : Memory) (task : Task) (name : Name) : Value :=
  memory.store (lookup base task name)

def saveRef (refs : Register → Option Loc) (register : Register) (location : Loc) :
    Register → Option Loc :=
  fun query => if query = register then some location else refs query

def suspend (task : Task) : Task := { task with phase := .waiting }

def resume (task : Task) : Task :=
  match task.phase with
  | .waiting => { task with phase := .running }
  | _ => task

/-- No store snapshot is saved. The initializer value is already evaluated. -/
def enterLocal (memory : Memory) (task : Task) (name : Name) (value : Value)
    (body continuation : List Command) : Memory × Task :=
  ({ store := write memory.store memory.next value, next := memory.next + 1 },
   { task with
     env := (name, memory.next) :: task.env
     code := body
     frames := { savedEnv := task.env, continuation } :: task.frames })

def enterCall (task : Task) (body continuation : List Command) : Task :=
  { task with
    code := body
    frames := { savedEnv := task.env, continuation } :: task.frames }

def leaveScope (task : Task) : Task :=
  match task.frames with
  | [] => { task with phase := .done .normal }
  | frame :: tail =>
      { task with env := frame.savedEnv, code := frame.continuation, frames := tail }

def beginUnwind (reason : Exit) (task : Task) : Task :=
  { task with code := [], phase := .unwinding reason }

def unwindOne (reason : Exit) (task : Task) : Task :=
  match task.frames with
  | [] => { task with code := [], phase := .done reason }
  | frame :: tail =>
      { task with
        env := frame.savedEnv
        code := []
        frames := tail
        phase := .unwinding reason }

def restoredEnv : Env → List Frame → Env
  | env, [] => env
  | _, frame :: tail => restoredEnv frame.savedEnv tail

/-- Whole-task exit only: no catch/finally/destructor semantics are asserted. -/
def unwindAll (reason : Exit) (task : Task) : Task :=
  { task with
    env := restoredEnv task.env task.frames
    code := []
    frames := []
    phase := .done reason }

structure Transition where
  memory : Memory
  task : Task
  writes : List Loc := []

def invalidReference (task : Task) : Task :=
  beginUnwind (.thrown (.bytes "invalid reference")) task

def step (base : Base) (memory : Memory) (task : Task) : Option Transition :=
  match task.phase with
  | .waiting | .done _ => none
  | .unwinding reason => some { memory, task := unwindOne reason task }
  | .running =>
    match task.code with
    | [] => some { memory, task := leaveScope task }
    | instruction :: rest =>
      let next := { task with code := rest }
      match instruction with
      | .observe name =>
          some { memory, task := { next with
            observations := task.observations ++ [observe base memory task name] } }
      | .assign name value =>
          let location := lookup base task name
          some {
            memory := { memory with store := write memory.store location value }
            task := next
            writes := [location] }
      | .capture register name =>
          some { memory, task := { next with
            refs := saveRef task.refs register (lookup base task name) } }
      | .observeRef register =>
          match task.refs register with
          | none => some { memory, task := invalidReference next }
          | some location => some { memory, task := { next with
              observations := task.observations ++ [memory.store location] } }
      | .assignRef register value =>
          match task.refs register with
          | none => some { memory, task := invalidReference next }
          | some location =>
              some {
                memory := { memory with store := write memory.store location value }
                task := next
                writes := [location] }
      | .localize name value body =>
          let entered := enterLocal memory task name value body rest
          some { memory := entered.1, task := entered.2, writes := [memory.next] }
      | .call body => some { memory, task := enterCall task body rest }
      | .yieldNow => some { memory, task := suspend next }
      | .raise value => some { memory, task := beginUnwind (.thrown value) next }

abbrev TaskId := Nat

structure System where
  base : Base
  memory : Memory
  tasks : TaskId → Task

def replaceTask (tasks : TaskId → Task) (id : TaskId) (task : Task) : TaskId → Task :=
  fun query => if query = id then task else tasks query

def schedule (id : TaskId) (system : System) : System :=
  match step system.base system.memory (system.tasks id) with
  | none => system
  | some transition =>
      { system with
        memory := transition.memory
        tasks := replaceTask system.tasks id transition.task }

def wake (id : TaskId) (system : System) : System :=
  { system with tasks := replaceTask system.tasks id (resume (system.tasks id)) }

/-- Cancellation delivery, not merely a request. Cleanup is separate stepping. -/
def deliverCancel (id : TaskId) (system : System) : System :=
  match (system.tasks id).phase with
  | .done _ => system
  | _ => { system with
      tasks := replaceTask system.tasks id (beginUnwind .cancelled (system.tasks id)) }

def runSteps : Nat → TaskId → System → System
  | 0, _, system => system
  | fuel + 1, id, system => runSteps fuel id (schedule id system)

def interleave : List TaskId → System → System
  | [], system => system
  | id :: tail, system => interleave tail (schedule id system)

end PerlLocal
