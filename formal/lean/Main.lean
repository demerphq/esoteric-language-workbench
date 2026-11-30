import PerlLocal.Examples
import PerlLocal.ScalarFinalizationEntryExamples
import PerlLocal.ScalarFinalizationLocalExamples
import PerlLocal.StructuralArrayLifetimeExamples
import PerlLocal.StructuralArrayWeakExamples
import PerlLocal.StructuralArrayLengthStagingExamples
import PerlLocal.StructuralArrayIndependentLengthExamples
import PerlLocal.NegativeLocalRetentionExamples
import PerlLocal.RetainedScalarWriteExamples
import PerlLocal.NegativeRestorationThresholdExamples
import PerlLocal.HashLocal
import PerlLocal.ArrayLocal
import PerlLocal.TiedHash
import PerlLocal.AggregateViews
import PerlLocal.HashScopeExamples
import PerlLocal.AllocationExamples
import PerlLocal.PathExamples
import PerlLocal.MixedExamples
import PerlLocal.ArrayScopeExamples
import PerlLocal.UnifiedExamples
import PerlLocal.EffectfulExamples
import PerlLocal.TiedEntryExamples
import PerlLocal.ReentrantExamples
import PerlLocal.LifetimeExamples
import PerlLocal.WeakSlotExamples
import PerlLocal.CellOwnerExamples
import PerlLocal.ArrayOwnerExamples
import PerlLocal.MixedOwnerExamples
import PerlLocal.TargetLifetimeExamples
import PerlLocal.ParentReleaseExamples
import PerlLocal.AliasedParentExamples
import PerlLocal.CapturedWriteExamples
import PerlLocal.ViewLifetimeExamples
import PerlLocal.SharedParentViewExamples
import PerlLocal.WritableParentViewExamples
import PerlLocal.MixedLifetimeExamples
import PerlLocal.MixedLifetimeWeakExamples
import PerlLocal.MixedLifetimeFinalizationExamples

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

def arrayLine (values : List Nat) : String :=
  String.intercalate "," (values.map toString)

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
  IO.print "103-array-reindex.pl\n"
  match ArrayLocal.enter (.fromStart 2) 20 [0, 1, 2, 3] with
  | none => IO.print "out-of-model\n"
  | some (array, saved) =>
    let body := array.drop 1 ++ [4]
    IO.println (arrayLine body)
    match ArrayLocal.restore saved body with
    | none => IO.print "out-of-model\n"
    | some restored => IO.println (arrayLine restored ++ "|" ++ toString saved.previous)
  IO.print "107-tied-hash-events.pl\n"
  IO.print (TiedHash.effects TiedHash.originalProbe)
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
  IO.print "114-negative-array-index.pl\n"
  match ArrayLocal.enter (.fromEnd 2) 20 [0, 1, 2, 3] with
  | none => IO.print "out-of-model\n"
  | some (array, saved) =>
    let body := array ++ [4]
    IO.println (arrayLine body)
    match ArrayLocal.restore saved body with
    | none => IO.print "out-of-model\n"
    | some restored => IO.println (arrayLine restored)
  IO.print "115-tied-prepare-install-failures.pl\n"
  IO.print TiedHash.preparationObservations
  IO.print "116-tied-nested-cleanup-failures.pl\n"
  IO.print TiedHash.cleanupObservations
  IO.print "117-tied-same-key-nesting.pl\n"
  IO.print TiedHash.sameKeyObservations
  IO.print "118-tied-install-and-restore-fail.pl\n"
  IO.print TiedHash.competingFailureObservations
  IO.print "119-lexical-hash-aggregate-local.pl\n"
  IO.print (AggregateViews.localLine AggregateViews.localized)
  IO.print AggregateViews.restoredLine
  IO.print "120-lexical-hash-nested-mutations.pl\n"
  IO.print HashScopeExamples.observations
  IO.print "121-hash-allocation-and-captured-cells.pl\n"
  IO.print AllocationExamples.observations
  IO.print "122-deep-hash-path-rebinding.pl\n"
  IO.print PathExamples.observations
  IO.print "123-mixed-path-array-topology.pl\n"
  IO.print MixedExamples.observations
  IO.print "124-array-local-signed-shape.pl\n"
  IO.print ArrayScopeExamples.observations
  IO.print "125-unified-hash-array-unwind.pl\n"
  IO.print UnifiedExamples.observations
  IO.print "126-effectful-unified-cleanup.pl\n"
  IO.print EffectfulExamples.observations
  IO.print "127-tied-entry-arm-and-older-cleanup.pl\n"
  IO.print TiedEntryExamples.observations
  IO.print "128-reentrant-callback-locals.pl\n"
  IO.print ReentrantExamples.observations
  IO.print "129-local-destruction-owners.pl\n"
  IO.print LifetimeExamples.observations
  IO.print "130-weakref-local-destruction.pl\n"
  IO.print LifetimeExamples.weakObservations
  IO.print "131-local-weak-slot.pl\n"
  IO.print WeakSlotExamples.observations
  IO.print "134-saved-weak-cell-alias.pl\n"
  IO.print CellOwnerExamples.savedAliasObservations
  IO.print "135-saved-weak-same-target.pl\n"
  IO.print WeakSlotExamples.sameObservations
  IO.print "136-cell-alias-vs-value-owner.pl\n"
  IO.print CellOwnerExamples.observations
  IO.print "137-array-restoration-ownership.pl\n"
  IO.print ArrayOwnerExamples.observations
  IO.print "138-mixed-path-owned-target.pl\n"
  IO.print MixedOwnerExamples.observations
  IO.print "139-mixed-unpinned-container-frontier.pl\n"
  IO.print AliasedParentExamples.observations139
  IO.print "140-parent-hash-edge-release.pl\n"
  IO.print AliasedParentExamples.observations140
  IO.print "141-parent-bar-cell-alias-frontier.pl\n"
  IO.print AliasedParentExamples.observations141
  IO.print "142-bar-cell-alias-release-order.pl\n"
  IO.print AliasedParentExamples.observations142
  IO.print "143-writable-bar-and-value-copies.pl\n"
  IO.print CapturedWriteExamples.observations143
  IO.print "144-copied-array-reinstallation.pl\n"
  IO.print CapturedWriteExamples.observations144
  IO.print "145-sole-owner-bar-overwrite.pl\n"
  IO.print CapturedWriteExamples.observations145
  IO.print "146-array-view-element-alias-lifetime.pl\n"
  IO.print ViewLifetimeExamples.observations146
  IO.print "147-shared-parent-cell-and-local-view.pl\n"
  IO.print SharedParentViewExamples.observations147
  IO.print "148-writable-shared-parent-view.pl\n"
  IO.print WritableParentViewExamples.observations148
  IO.print "149-mixed-cell-identity-final-frame.pl\n"
  IO.print MixedLifetimeExamples.observations149
  IO.print "150-weak-parent-frame-lifetime.pl\n"
  IO.print MixedLifetimeWeakExamples.observations150
  IO.print "151-structural-local-owning-edges.pl\n"
  IO.print StructuralArrayLifetimeExamples.observations151
  IO.print "152-automatic-finalizer-argument-owners.pl\n"
  IO.print MixedLifetimeFinalizationExamples.observations152
  IO.print "156-local-blessed-scalar-nested-finalization.pl\n"
  IO.print ScalarFinalizationEntryExamples.observations156
  IO.print "157-nested-child-argument-local-unwind.pl\n"
  IO.print ScalarFinalizationLocalExamples.observations157
  IO.print "158-structural-scalar-alias-holders.pl\n"
  IO.print StructuralArrayLifetimeExamples.observations158
  IO.print "160-removed-scalar-and-referent-weak-lifetimes.pl\n"
  IO.print StructuralArrayWeakExamples.observations160
  IO.print "161-array-removal-callback-length-stages.pl\n"
  IO.print StructuralArrayIndependentLengthExamples.output
  IO.print "162-negative-restoration-length-thresholds.pl\n"
  IO.print NegativeRestorationThresholdExamples.output
  IO.print "163-sparse-prefix-callback-length-stages.pl\n"
  IO.print StructuralArrayLengthStagingExamples.output
  IO.print "164-negative-retention-preserves-writable-scalar.pl\n"
  IO.print RetainedScalarWriteExamples.output
  IO.print "165-negative-underflow-does-not-block-older-restore.pl\n"
  IO.print NegativeLocalRetentionExamples.output
