import PerlLocal.MixedLifetimeFinalizationLaws
import PerlLocal.MixedLifetimeCallbackDomain

/-! A public callback instruction cursor. Scheduler pauses retain the next
instruction and all runtime roots; successful ticks consume one instruction.
Parallel peer execution and guest exceptions are not modeled by this cursor. -/
namespace PerlLocal.MixedLifetimeCallbackCursor
open MixedLifetime MixedLifetimeFinalization MixedLifetimeFinalizationLaws

inductive Instruction where
  | observe
  | copy
  | capture
  | clear
  | local (text : String)
  | leave
  | write (index : Nat) (text : String)
  | dropCopy
  | dropCapture
  | finish
  deriving DecidableEq

def Instruction.isFinish : Instruction → Bool
  | .finish => true
  | _ => false

def execute (cfg : Config) (instruction : Instruction) (runtime : Runtime size) : Option (Runtime size) :=
  match instruction with
  | .observe => observeArgument runtime
  | .copy => rescueValue cfg runtime
  | .capture => rescueCell cfg runtime
  | .clear => clearArguments cfg runtime.arguments.length runtime
  | .local text => localArgument cfg text runtime
  | .leave => leaveArgument cfg runtime
  | .write index text => writeReferentText cfg index text runtime
  | .dropCopy => dropRescuedValue cfg runtime
  | .dropCapture => dropRescuedCell cfg runtime
  | .finish => returnWithArgumentUnwind cfg runtime

structure Cursor (size : Nat) where
  runtime : Runtime size
  code : List Instruction
  next : Nat := 0
  ticket : Nat
  task : Fin size
  paused : Bool := false
  done : Bool := false

def start (runtime : Runtime size) (code : List Instruction) : Option (Cursor size) := do
  if runtime.awaitingStart then
    let ticket ← runtime.active
    if runtime.memory.selected = ticket.task then
      some { runtime := { runtime with awaitingStart := false }, code, ticket := ticket.identity, task := ticket.task }
    else none
  else none

def pause (cursor : Cursor size) : Cursor size := { cursor with paused := true }
def resume (cursor : Cursor size) : Cursor size := { cursor with paused := false }

theorem actual_registration_keeps_the_runtime_and_supplied_code
    (runtime : Runtime size) (code : List Instruction) (cursor : Cursor size)
    (completed : start runtime code = some cursor) :
    cursor.runtime = { runtime with awaitingStart := false } ∧ cursor.code = code := by
  unfold start at completed
  split at completed
  · simp only [Bind.bind,Option.bind_eq_some_iff] at completed
    obtain ⟨ticket,_active,completed⟩ := completed
    split at completed
    · cases completed; exact ⟨rfl,rfl⟩
    · cases completed
  · cases completed


def tick (cfg : Config) (cursor : Cursor size) : Option (Cursor size) := do
  if cursor.runtime.awaitingStart ∨ cursor.paused ∨ cursor.done then none else
    let ticket ← cursor.runtime.active
    if ticket.identity = cursor.ticket ∧ ticket.task = cursor.task ∧ cursor.runtime.memory.selected = cursor.task then
      let instruction ← ArrayLocal.getAt cursor.code cursor.next
      let runtime ← execute cfg instruction cursor.runtime
      some { cursor with
        runtime := { runtime with awaitingStart := false }
        next := cursor.next + 1, done := instruction.isFinish }
    else none

theorem successful_tick_has_an_active_input (cfg : Config) (cursor after : Cursor size)
    (completed : tick cfg cursor = some after) : cursor.runtime.active.isSome = true := by
  unfold tick at completed
  split at completed
  · cases completed
  · simp only [Bind.bind,Option.bind_eq_some_iff] at completed
    obtain ⟨ticket,active,_rest⟩ := completed
    rw [active]
    rfl

inductive Command where
  | tick | pause | resume

def step (cfg : Config) (command : Command) (cursor : Cursor size) : Option (Cursor size) :=
  match command with
  | .tick => tick cfg cursor
  | .pause => some (pause cursor)
  | .resume => some (resume cursor)

def run (cfg : Config) : List Command → Cursor size → Option (Cursor size)
  | [], cursor => some cursor
  | command :: rest, cursor => (step cfg command cursor).bind (run cfg rest)

def tickCount : List Command → Nat
  | [] => 0
  | .tick :: rest => tickCount rest + 1
  | .pause :: rest | .resume :: rest => tickCount rest

/-- This is the public callback-phase alignment contract, in addition to the
actual holder/object counts. Generic preservation of this contract is next. -/
def Aligned (cfg : Config) (runtime : Runtime size) : Prop :=
  match runtime.active with
  | none => runtime.invocation = none ∧ runtime.arguments = [] ∧ runtime.argumentFrames = [] ∧ runtime.waiting = none
  | some ticket =>
      ticket.task = runtime.memory.selected ∧ runtime.invocation = some ticket.argument ∧
      CellOwners.lookup runtime.memory.cells ticket.argument = some (.strong cfg.target) ∧
      writable runtime ticket.argument = false ∧ ticket.continuation = runtime.waiting ∧
      ∀ pending, ticket.continuation = some pending → pending.task = ticket.task ∧
        (runtime.memory.tasks ticket.task).view = some pending.cells

theorem pause_and_resume_preserve_the_pending_instruction_and_roots (cursor : Cursor size) :
    (resume (pause cursor)).next = cursor.next ∧ (resume (pause cursor)).code = cursor.code ∧
    (resume (pause cursor)).runtime = cursor.runtime ∧
    (resume (pause cursor)).ticket = cursor.ticket ∧ (resume (pause cursor)).task = cursor.task := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem paused_callbacks_cannot_execute_an_instruction (cfg : Config) (cursor : Cursor size) :
    tick cfg (pause cursor) = none := by
  simp only [tick, pause, true_or, or_true, ↓reduceIte]

theorem completed_tick_advances_exactly_once (cfg : Config) (cursor after : Cursor size)
    (completed : tick cfg cursor = some after) :
    after.next = cursor.next + 1 ∧ after.code = cursor.code ∧ after.ticket = cursor.ticket ∧ after.task = cursor.task := by
  unfold tick at completed
  split at completed
  · cases completed
  · simp only [Bind.bind, Option.bind_eq_some_iff] at completed
    rcases completed with ⟨ticket, _, completed⟩
    split at completed
    · simp only [Option.bind_eq_some_iff] at completed
      rcases completed with ⟨instruction, _, runtime, _, same⟩
      cases same
      exact ⟨rfl,rfl,rfl,rfl⟩
    · cases completed

theorem command_consumes_only_its_actual_tick (cfg : Config) (command : Command)
    (cursor after : Cursor size) (completed : step cfg command cursor = some after) :
    after.next = cursor.next + tickCount [command] ∧ after.code = cursor.code ∧
      after.ticket = cursor.ticket ∧ after.task = cursor.task := by
  cases command with
  | tick => exact completed_tick_advances_exactly_once cfg cursor after completed
  | pause | resume => cases completed; exact ⟨rfl,rfl,rfl,rfl⟩

theorem successful_scheduler_traces_do_not_replay_completed_positions (cfg : Config)
    (commands : List Command) (cursor after : Cursor size)
    (completed : run cfg commands cursor = some after) :
    after.next = cursor.next + tickCount commands ∧ after.code = cursor.code ∧
      after.ticket = cursor.ticket ∧ after.task = cursor.task := by
  induction commands generalizing cursor with
  | nil => cases completed; exact ⟨(Nat.add_zero _).symm,rfl,rfl,rfl⟩
  | cons command rest ih =>
      simp only [run, Option.bind_eq_some_iff] at completed
      rcases completed with ⟨next, first, completed⟩
      have one := command_consumes_only_its_actual_tick cfg command cursor next first
      have later := ih next completed
      refine ⟨?_, later.2.1.trans one.2.1, later.2.2.1.trans one.2.2.1, later.2.2.2.trans one.2.2.2⟩
      cases command <;> simp only [tickCount] at one ⊢ <;> omega


def PublishedHistory (runtime : Runtime size) : Prop :=
  runtime.dispatched.Nodup ∧ match runtime.active with
    | none => True
    | some ticket => ticket.identity ∈ runtime.dispatched ∧ ticket.identity + 1 = runtime.nextTicket

theorem actual_episode_publication_appends_one_fresh_latest_ticket (cfg : Config)
    (before after : Runtime size) (history : FreshHistory before) (publication : PublishedHistory before)
    (completed : beginEpisode cfg before = some after) : PublishedHistory after := by
  have fresh := (fresh_episode_does_not_reuse_a_prior_ticket cfg before after history completed).1
  rw [MixedLifetimeFinalizationOwnership.actual_episode_has_the_concrete_ownership_publication cfg before after completed]
  refine ⟨?_,List.mem_append_right _ List.mem_cons_self,rfl⟩
  apply List.nodup_append.mpr
  refine ⟨publication.1,?_,?_⟩
  · exact List.Pairwise.cons (fun _ impossible => nomatch impossible) List.Pairwise.nil
  · intro old member identity singleton same
    cases singleton with
    | head => exact fresh (same ▸ member)
    | tail _ impossible => cases impossible

/-- A depth-zero private view exists exactly when this task's deferred
retirement owns it. Dropping both records cannot hide an abandoned view. -/
structure NativeAlignment (cfg : Config) (runtime : Runtime size) : Prop where
  depths : ∀ who, (runtime.memory.tasks who).arrayDepth = (runtime.memory.tasks who).frameOwners
  targets : ∀ who frame, frame ∈ (runtime.memory.tasks who).pending → match frame with
    | .hash _ => True
    | .array target _ _ => target = cfg.target
  views : ∀ who, match runtime.waiting with
    | none => (runtime.memory.tasks who).view.isSome = decide (0 < (runtime.memory.tasks who).arrayDepth)
    | some pending => if who = pending.task then
        (runtime.memory.tasks who).arrayDepth = 0 ∧ (runtime.memory.tasks who).view = some pending.cells
      else (runtime.memory.tasks who).view.isSome = decide (0 < (runtime.memory.tasks who).arrayDepth)

structure FramedWellFormed (cfg : Config) (retained : List Nat) (cursor : Cursor size) : Prop where
  ownership : FramedOwnership cfg retained cursor.runtime
  domain : MixedLifetimeCallbackDomain.Domain cfg cursor.runtime
  native : NativeAlignment cfg cursor.runtime
  alignment : Aligned cfg cursor.runtime
  history : FreshHistory cursor.runtime
  publication : PublishedHistory cursor.runtime
  position : cursor.next ≤ cursor.code.length
  phase : if cursor.done then cursor.runtime.active = none else
    ∃ ticket, cursor.runtime.active = some ticket ∧ ticket.identity = cursor.ticket ∧ ticket.task = cursor.task
  registered : cursor.runtime.awaitingStart = false

/-- Ordinary callback entry is the specialization with no external retained
holders. The same phase/history contract also applies to framed cleanup. -/
abbrev WellFormed (cfg : Config) (cursor : Cursor size) : Prop :=
  FramedWellFormed cfg [] cursor

theorem scheduler_pause_preserves_framed_callback_boundary (cfg : Config) (retained : List Nat)
    (cursor : Cursor size) (valid : FramedWellFormed cfg retained cursor) :
    FramedWellFormed cfg retained (pause cursor) :=
  ⟨valid.ownership, valid.domain, valid.native, valid.alignment, valid.history, valid.publication, valid.position, valid.phase, valid.registered⟩

theorem scheduler_resume_preserves_framed_callback_boundary (cfg : Config) (retained : List Nat)
    (cursor : Cursor size) (valid : FramedWellFormed cfg retained cursor) :
    FramedWellFormed cfg retained (resume cursor) :=
  ⟨valid.ownership, valid.domain, valid.native, valid.alignment, valid.history, valid.publication, valid.position, valid.phase, valid.registered⟩

theorem scheduler_pause_preserves_callback_boundary (cfg : Config) (cursor : Cursor size)
    (valid : WellFormed cfg cursor) : WellFormed cfg (pause cursor) :=
  scheduler_pause_preserves_framed_callback_boundary cfg [] cursor valid

theorem scheduler_resume_preserves_callback_boundary (cfg : Config) (cursor : Cursor size)
    (valid : WellFormed cfg cursor) : WellFormed cfg (resume cursor) :=
  scheduler_resume_preserves_framed_callback_boundary cfg [] cursor valid

theorem completed_callbacks_cannot_execute_again (cfg : Config) (cursor : Cursor size)
    (done : cursor.done = true) : tick cfg cursor = none := by
  simp only [tick, done, or_true, ↓reduceIte]

theorem actual_start_establishes_the_framed_callback_boundary (cfg : Config) (retained : List Nat)
    (runtime : Runtime size) (code : List Instruction) (cursor : Cursor size)
    (ownership : FramedOwnership cfg retained runtime) (aligned : Aligned cfg runtime) (history : FreshHistory runtime)
    (publication : PublishedHistory runtime)
    (domain : MixedLifetimeCallbackDomain.Domain cfg runtime)
    (native : NativeAlignment cfg runtime)
    (completed : start runtime code = some cursor) : FramedWellFormed cfg retained cursor := by
  unfold start at completed
  split at completed
  · simp only [Bind.bind, Option.bind_eq_some_iff] at completed
    rcases completed with ⟨ticket, active, completed⟩
    split at completed
    · cases completed
      exact ⟨⟨ownership.counted, ownership.occupied, ownership.objects, ownership.live, ownership.canonical⟩,
        ⟨domain.admitted, domain.children, domain.separated, domain.readonlyBounded⟩,
        ⟨native.depths, native.targets, native.views⟩,
        aligned, history, publication, Nat.zero_le _, ⟨ticket, active, rfl, rfl⟩, rfl⟩
    · cases completed
  · cases completed

theorem actual_start_establishes_the_public_callback_boundary (cfg : Config)
    (runtime : Runtime size) (code : List Instruction) (cursor : Cursor size)
    (ownership : Ownership cfg runtime) (aligned : Aligned cfg runtime) (history : FreshHistory runtime)
    (publication : PublishedHistory runtime)
    (domain : MixedLifetimeCallbackDomain.Domain cfg runtime)
    (native : NativeAlignment cfg runtime)
    (completed : start runtime code = some cursor) : WellFormed cfg cursor :=
  actual_start_establishes_the_framed_callback_boundary cfg [] runtime code cursor
    ownership aligned history publication domain native completed

theorem executing_callback_cannot_start_another_cursor (cfg : Config)
    (cursor : Cursor size) (code : List Instruction) (valid : WellFormed cfg cursor) :
    start cursor.runtime code = none := by
  simp only [start, valid.registered, Bool.false_eq_true, ↓reduceIte]

theorem successful_tick_keeps_initialization_consumed (cfg : Config) (cursor after : Cursor size)
    (completed : tick cfg cursor = some after) : after.runtime.awaitingStart = false := by
  unfold tick at completed
  split at completed
  · cases completed
  · simp only [Bind.bind, Option.bind_eq_some_iff] at completed
    rcases completed with ⟨ticket, _, completed⟩
    split at completed
    · simp only [Option.bind_eq_some_iff] at completed
      rcases completed with ⟨instruction, _, runtime, _, same⟩
      cases same; rfl
    · cases completed

theorem scheduler_traces_cannot_reinitialize_the_executing_episode (cfg : Config)
    (commands : List Command) (cursor after : Cursor size) (code : List Instruction)
    (registered : cursor.runtime.awaitingStart = false)
    (completed : run cfg commands cursor = some after) :
    after.runtime.awaitingStart = false ∧ start after.runtime code = none := by
  have marker : after.runtime.awaitingStart = false := by
    induction commands generalizing cursor with
    | nil => cases completed; exact registered
    | cons command rest ih =>
        simp only [run, Option.bind_eq_some_iff] at completed
        rcases completed with ⟨next, first, completed⟩
        have nextRegistered : next.runtime.awaitingStart = false := by
          cases command with
          | tick => exact successful_tick_keeps_initialization_consumed cfg cursor next first
          | pause | resume => cases first; exact registered
        exact ih next nextRegistered completed
  exact ⟨marker, by simp only [start, marker, Bool.false_eq_true, ↓reduceIte]⟩


/-- This is an ownership projection. Runtime read-only attributes remain
necessary for later guest writes through escaped invocation-cell aliases. -/
theorem quiescent_runtime_has_native_ownership_invariants (cfg : Config) (runtime : Runtime size)
    (ownership : Ownership cfg runtime) (domain : MixedLifetimeCallbackDomain.Domain cfg runtime)
    (native : NativeAlignment cfg runtime) (aligned : Aligned cfg runtime) (active : runtime.active = none) :
    MixedLifetime.Valid cfg runtime.memory := by
  have aligned := aligned
  simp only [Aligned, active] at aligned
  have roots : MixedLifetimeFinalization.roots runtime = MixedLifetime.roots runtime.memory := by
    simp only [MixedLifetimeFinalization.roots, continuationRoots, aligned.1, aligned.2.1,
      aligned.2.2.1, Option.toList_none, List.nil_append, List.append_nil]
  refine ⟨?_, ownership.occupied, ownership.objects, ?_, ownership.canonical,
    native.depths, ?_, native.targets, domain.admitted, domain.children, ?_⟩
  · intro cell
    have counted := ownership.counted cell
    rw [roots] at counted
    exact counted
  · simpa only [active, Option.isSome_none, Bool.false_eq_true, or_false] using ownership.live
  · intro who
    have views := native.views who
    rw [aligned.2.2.2] at views
    exact views
  · apply List.all_eq_true.mpr
    intro parent member
    exact List.all_eq_true.mp domain.separated parent (List.mem_append.mpr (Or.inl member))

theorem completed_public_callback_has_native_ownership_invariants (cfg : Config)
    (cursor : Cursor size) (valid : WellFormed cfg cursor) (done : cursor.done = true) :
    MixedLifetime.Valid cfg cursor.runtime.memory := by
  have active := valid.phase
  rw [done] at active
  exact quiescent_runtime_has_native_ownership_invariants cfg cursor.runtime valid.ownership valid.domain valid.native valid.alignment active

end PerlLocal.MixedLifetimeCallbackCursor
