import PerlLocal.Examples

open PerlLocal PerlLocal.Examples

def render : Value → String
  | .integer value => toString value
  | .bytes value => value
  | .undef => "undef"
  | .reference location => s!"ref:{location}"

def line (values : List Value) : String :=
  String.intercalate "|" (values.map render) ++ "\n"

def main : IO Unit := do
  IO.print "001-scalar-alias.pl\n"
  let values := (scalarAliases.tasks 0).observations
  IO.print (line (values.take 3) ++ line (values.drop 3))
  IO.print "002-dynamic-call.pl\n"
  for value in (dynamicCall.tasks 0).observations do IO.print (line [value])
  IO.print "003-exception-restore.pl\n"
  IO.print (line [exceptional.memory.store 0, exceptional.memory.store 0,
    exceptional.memory.store 1])
  IO.print "thrown\n"
  IO.print "004-initializer-order.pl\n"
  let values := (initializer.tasks 0).observations
  IO.print (line (values.take 1) ++ line ((values.drop 1).take 2) ++ line (values.drop 3))
