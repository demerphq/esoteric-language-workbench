# The lexical hash example

The motivating case is ordinary Perl:

```perl
my %foo = (bar => [1,2,3]);
{
    local $foo{bar} = {a => "b"};
    # foo{bar} is the temporary hash reference here
}
# foo{bar} is the original array reference again
```

This localizes an element of the lexical hash, not the lexical variable itself.
The selected scalar's value can change reference kind. Neither the syntax nor
that change requires copying the original array or the replacement hash.

## The three identities

The model distinguishes the hash object identified by `%foo`, its element's
selected scalar cell, and the aggregate referenced by that cell:

| State | Canonical place | Selected scalar cell | Cell contents |
|---|---|---|---|
| Before / after the scope | (hash 10, key `bar`) | Cell 0 | Array reference 20 |
| Inside the scope | (hash 10, key `bar`) | Cell 1 | Hash reference 30 |

Array 20 contains `[1,2,3]`. Hash 30 has an entry `a` whose scalar contains `b`.
The numbers are logical identities in an explicitly elaborated example, not
addresses or a parser's output.

A reference to `%foo` still identifies hash 10, so element lookup through that
alias consults the same canonical place and sees the current task's selection.
An earlier reference to the original array identifies array 20 directly; it
continues to reach that array during localization. A direct reference to the
old scalar cell is also distinct from a new lookup of the hash entry.

## Checked async construction

`AggregateViews.lean` uses the concrete persistent radix tree from `Views`,
with actual get/put operations. One retained continuation has the original
root; another has a root redirecting `(hash 10, bar)` to cell 1 and retains the
original root for restoration. Both use the same heap.

`selecting_continuation_selects_aggregate_kind` proves that selecting those
continuations produces the array reference or hash reference respectively,
even after any finite sequence of other selector switches.
`arbitrary_switches_keep_both_aggregate_views` also preserves the nested `a`
lookup, saved restoration root and absence of scheduler-generated callbacks.
The simultaneous incompatible views are of the same hash identity.

The general `redirected_hash_element_reads_temporary` law is independent of
whether the hash was obtained lexically, through a global, or by following
other references. It is also independent of the temporary value's kind.
All relevant source operations must still be elaborated through that access
path; the theorem does not establish a complete Perl elaborator.

Restoration selects the saved root against the current heap. The theorem
`restored_view_uses_current_array` allows arbitrary current contents of array
20, so mutations through an old array reference are not rolled back.
Unrelated base edits must likewise survive; the separate ordinary-hash
refinement proves their preservation for its finite-edit model. A saved root
must never be interpreted as a snapshot of all mutable data.

## Work and limits

The selector operation writes only the selected continuation ID. It does not
receive or traverse aggregate payloads. The radix point update receives a key
and a scalar-cell handle, and constructs only the key path. The checked node
count is key length plus one, independent of either referenced aggregate's
size. Heap allocation, initialization and temporary-cell freshness are
separate obligations; both cells are already initialized in this example.
These are the existing handle/RAM operation counts, not native benchmarks.

The example's key encoding distinguishes exactly the two queried places.
It is explicitly not a globally collision-free interner. The generic law for
unrelated places requires distinct encoded keys; general lifetime/encoding
and arbitrary container primitives remain open.

Probe 119 independently executes the sequential example in ordinary Perl
5.44.0, retaining a hash alias and the old array reference. The model executable
matches `HASH:b:1,2,3` inside the scope and `ARRAY:1,2,3` after it. Ordinary Perl
has no built-in async oracle; the two-continuation theorem describes the
proposed extension. Peer writes, spawn inheritance, shared-binding conflicts
and generator parentage still need explicit contracts.

This case therefore has a concrete checked construction. Full Perl support
requires extending its mediation and restoration laws to every relevant
operation, rather than restricting localization to global names.

## Nested scopes, edits and real restoration frames

`HashScopes.lean` strengthens the initial construction. A frame records the
captured canonical key and its **previous raw override**, which is one of:
inherit from base (`none`), an explicit deletion (`some absent`), or an explicit
entry. Exit restores only that key in the current tree. It never replaces the
whole current root with an old root.

This distinction matters in two ways. First, an unrelated new key inserted
during the body must survive. `HashScopeExamples` includes a checked
counterexample: selecting the old whole root loses that insertion, whereas
point restoration preserves it. Second, a key that previously inherited from
the base must inherit again after exit. Saving only its visible cell would
install a stale override. `restored_lookup_tracks_future_base` proves that
the restored lookup agrees with the previous view for any future base heap.
It does not choose a policy for concurrent base-binding conflicts.

Generic laws cover arbitrary finite sequences of the modeled binding edits,
selected-cell writes, direct-cell writes and array pushes. They preserve frame
identity. Exit restores the captured place, preserves all other current entry
lookups, and retains the entire current heap. Nested localization of the same
place restores the outer cell on the first exit and the original override on
the second, even after deletion and replacement in the inner body.

The runtime has one shared heap and a distinct scope record per task. Selection
changes only the selected task ID. `arbitrary_peer_operations_keep_scope`
proves that any finite sequence of other tasks entering, leaving or editing
preserves this task's view and frames. This is deliberately weaker than value
isolation: a peer can mutate a scalar or aggregate reached by a shared reference.
Task-pool updates are function-valued overrides in this proof kernel. Their
lookup/dispatch complexity is not proved constant-time; it is separate from
the selector operation and radix path bounds.

Radix removal prunes a node when it becomes empty. Its lookup laws preserve
other keys and restore inheritance at the target. Erasing a temporary singleton
path from an initially empty view returns exactly the empty tree, rather than
retaining a chain of empty nodes. Either restoration mode visits or constructs
at most key-length-plus-one path nodes; this excludes last-owner reclamation.
There is no proved global retained-memory bound for arbitrary runtime histories.

Probe 120 adds a nested lexical example. It captures references to the outer
and inner temporary cells, deletes/reinserts the entry in both scopes, pushes
onto the original array, edits an unrelated existing scalar, inserts an
unrelated new key and assigns the restored entry later. All observations match
the independently elaborated model. Its output is:

```text
inner:inner:b:9:1,2,3,4
outer:replacement:B:changed
after:ARRAY:1,2,3,4:B:changed:kept
later:7:B
```

These scope operations are explicit commands, not a Perl source interpreter.
Absent-entry assignment/autovivification is not modeled: structural insertion
is an explicit binding edit. Cells are preallocated, the example encoding is
distinct only for its queried places, and function-valued cell/array stores
remain specifications. Exception delivery, magic callbacks, allocation and
general lvalue evaluation still require integration with the other kernels.

## Fresh allocation and actual absent-entry assignment

`HashAllocation.lean` now supplies fresh scalar cells to the ordinary scope
model. A monotone `next` counter separates allocated IDs from arbitrary values
returned by the mathematical total cell store. `WellFormed` bounds every base
entry, raw radix entry, saved frame override and explicitly captured scalar
root below `next`. Local entry initializes cell `next`, advances the supply and
redirects the captured place to it. Every old cell below the old bound keeps
its contents during allocation.

Assignment to a present cell preserves identity and the supply, including
when its previous value is undef. Assignment to an absent entry initializes
one fresh cell and installs its binding. Deleting an entry never rewinds the
supply. Reassignment therefore cannot retarget a reference to its removed
cell. Scope exit restores bindings while leaving all escaped cells allocated
and retaining their writes. Arbitrary finite modeled command sequences
preserve well-formedness and a monotone supply.

The pool uses one shared supply for all tasks. Each abstract atomic command
updates the shared heap/supply and just the executing task's scope/captured
roots. The global invariant is checked for every task after any finite
interleaving. Consequently a fresh ID cannot alias another task's saved or
captured scalar root. A computed two-task example localizes the same place
twice with distinct fresh cells and unwinds the earlier task while the later
task remains localized. Its escaped temporary can still be written after exit.

Probe 121 compares dynamic allocation commands with Perl: an existing undef
cell keeps its old reference after assignment; a replacement after deletion
gets a distinct captured cell; writes through old and temporary references
survive unwind. Localizing an absent key to undef makes it exist in scope,
then disappear on exit, while its captured temporary remains writable.

The allocator uses unbounded natural IDs without reuse. This is not a finite
handle allocator, GC or a proof of parallel atomic implementation. Pool/cell
maps remain function-valued specifications. Aggregate object allocation and
arbitrary Perl heap reachability are separate obligations: the current Datum
has aggregate references, not embedded scalar-reference roots. The raw capture
command captures an existing selected cell only; it does not implement Perl's
reference-taking autovivification for an absent entry. Delete here models
void-context membership removal, not its returned value. `Entry.object` at an
ordinary scalar entry is excluded by elaboration; assignment to that invalid
representation is an explicit modeled no-op, not a Perl behavior promise.

## Arbitrarily deep existing hash paths

`HashPaths.lean` adds explicit lvalue resolution through a finite list of
already-existing hash-reference parents. At each hop it reads the entry through
the current radix view and requires a hash reference. A successful resolution
captures the final container identity; the final key then identifies a canonical
place. Localization allocates its fresh scalar and records that place in the
restoration frame. Equal root identities resolve to the same target.

The path-localization theorem preserves allocation bounds. Its restoration
theorem allows arbitrary finite modeled body edits, including ancestor
rebinding, and restores the originally captured place without walking the path
again. This matters when the source expression would resolve to a completely
different container by scope exit.

The checked resolution-work bound is `D*(W+2)+1` for D parent hops and encoded
keys bounded by W. It counts one dispatch and the radix lookup per hop, plus
a final return, using the existing logical-handle RAM assumption. The bound
does not involve total object-graph size. This work happens during lvalue
evaluation; the frame and view remain retained across context switches.
Collision-free encoding for all queried live places remains a separate
semantic obligation from this conditional width bound.
Final-key interning, fresh allocation, scope entry and unwind have their own
costs; they are not included in this parent-resolution bound. The arbitrary
body-edit restoration theorem uses `HashScopes.Edit`; it does not by itself
prove source equivalence for every allocation-capable body operation.

Probe 122 starts with a lexical root containing `branch->{leaf}->{bar}`.
It localizes the final array reference to a hash reference, then replaces
`branch` with a different subtree. The captured original final container sees
the temporary hash and is later restored to the original array. The newly
rebound path continues to see its new array throughout. The model resolves
both paths from actual current heap/view fields and allocates the temporary
cell dynamically; its initial allocation bounds are checked separately.

This resolver deliberately excludes mixed array hops, autovivification,
magical access and source-level RHS evaluation order. The RHS value is already
computed at its interface. A failed hop returns `none`; it is not a claim about
Perl's diagnostics or creation behavior. This is a general existing-hash-path
result rather than full Perl lvalue elaboration.
