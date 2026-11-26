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
