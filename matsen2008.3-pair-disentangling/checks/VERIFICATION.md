# Verification ledger

## Completed

- Original theorem, local bridge, and O(n^7) question checked in the published
  Matsen–Mossel–Steel paper.
- Humphries Chapter 6 reviewed: the separating-set construction is a genuine
  predecessor and receives explicit credit. Sullivant's four-page paper reviewed;
  its subject is disentangling-number bounds. Breen-McKay Chapter 5 inspected for
  later context. This is a bounded literature audit, not a priority certification.
- Exact reconstruction checks: all 5,692 unordered pairs for n=3..6; 1,150 seeded
  larger pairs n=7..40; 636 disjoint-quartet phase tests; 600 five-leaf determinacy
  cases. Every output pair and raw query bound passed. See `results.json`.
- Concrete cost review fixed a repeated-representative-walk issue: algorithm nodes
  now store their representative in an identity-based dataclass. No recursive
  tuple hashing is used by the algorithm; tuples are produced only once at output.
- Lean source proofs supplied for 15 independently stated targets. Source review
  is mathematical/API inspection only, without invoking Lean.

## Formal model and alignment

`LocalFive` requires each five-leaf quartet table to be one of 15 explicit binary
tree codes. The determinacy lemma and bridge are proved from this representation;
they are not assumed. The correspondence from ordinary unrooted graph trees to
this finite code representation is standard background, described in the paper
and checked for all five-leaf trees by the independent executable test.

`NodeTree` is an ordinary finite binary tree with natural-number labels. Its
rooted triples are defined by actual clades. `insert_erase_largest` proves the
concrete insertion step from erasure with unary suppression, assuming distinct
labels and canonical minimum-label child order. `insertion_cost_le` proves the
number of queried internal nodes is at most the number of old leaves minus one.

`Learner` is a bounded deterministic decision tree. The adaptive theorem takes
correct single-learner outputs as explicit hypotheses, then proves that the
unordered detector either finds a disagreement or certifies equal decoded
outputs. `detect_observable` proves that the detector depends only on the
unordered observations. The separate insertion theorem supplies the substantive
tree reconstruction step; the finite-list orchestration, ordinary restriction
composition, relabeling glue, graph-to-`LocalFive` connection, composition of the
oriented-query lifting with the learner, and RAM-cost implementation refinement
are not fully formalized here. The generic adaptive theorem expressly assumes
`run L p₀ = o₀` and `run L p₁ = o₁`; its `25K` budget theorem is arithmetic over
the detector cost and two bounded learner runs. The main paper theorem is
therefore **not** labeled an end-to-end Lean-verified program theorem.

`Hierarchy` uses laminar clades, binary branching, and LCA membership/minimality.
The proof derives, rather than assumes, that every nonsingleton clade is an LCA
clade and that rooted triples recover the complete clade family.

## Not run or claimed

- Lean elaboration or compilation.
- Lean kernel acceptance, an axiom dependency audit, Comparator or Nanoda.
- End-to-end refinement of the Python implementation into a Lean program.
- Exhaustive validation for arbitrary n; finite tests supplement the proof.
- Formal total recognition of inconsistent input tables.
- Independent human review, definitive originality certification, or submission
  to Palomar or a publication venue.

The standard permitted axiom list in the Comparator configuration is a policy
for a future check, not a report from a completed check. Challenge holes are the
intended targets; proof libraries and Solution contain no holes or new axioms.
