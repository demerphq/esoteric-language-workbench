import PerlLocal.Examples
import PerlLocal.HashLocal

open PerlLocal PerlLocal.Examples

def render : Value → String
  | .integer value => toString value
  | .bytes value => value
  | .undef => "undef"
  | .reference location => s!"ref:{location}"

def line (values : List Value) : String :=
  String.intercalate "|" (values.map render) ++ "\n"

def capturedValue (system : System) (register : Register) : Value :=
  match (system.tasks 0).refs register with
  | none => .undef
  | some location => system.memory.store location

def main : IO Unit := do
  IO.print "001-scalar-alias.pl\n"
  let values := (scalarAliases.tasks 0).observations
  IO.print (line (values.take 3) ++ line (values.drop 3))
  IO.print "002-dynamic-call.pl\n"
  for value in (dynamicCall.tasks 0).observations do IO.print (line [value])
  IO.print "003-exception-restore.pl\n"
  IO.print (line [observe exceptional.base exceptional.memory (exceptional.tasks 0) "g",
    capturedValue exceptional 0, capturedValue exceptional 1])
  IO.print (match (exceptional.tasks 0).phase with
    | .done (.thrown _) => "thrown\n"
    | _ => "wrong\n")
  IO.print "004-initializer-order.pl\n"
  let values := (initializer.tasks 0).observations
  IO.print (line (values.take 1) ++ line ((values.drop 1).take 2) ++ line (values.drop 3))
  IO.print "113-nested-path-rebinding.pl\n"
  let active := HashLocal.flatten (HashLocal.viewEdits HashLocal.exampleView HashLocal.exampleEdits)
  let restored := (HashLocal.viewEdits HashLocal.exampleView HashLocal.exampleEdits).base
  IO.print (line [HashLocal.entryValue active (.hashElement 7 "x"), HashLocal.childValue active])
  let presence := match restored (.hashElement 7 "y") with
    | .absent => "absent"
    | _ => "present"
  IO.print (line [HashLocal.entryValue restored (.hashElement 7 "x"), .bytes presence,
    HashLocal.entryValue restored (.hashElement 7 "z"), HashLocal.childValue restored,
    HashLocal.capturedValue HashLocal.oldReference,
    HashLocal.capturedValue HashLocal.temporaryReference])
