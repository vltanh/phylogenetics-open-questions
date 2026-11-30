# Model, literature, and proof-scope audit

Audit date: 29 November 2026.

## Target and priority

`questions.tsv`, row `wu2011.1`, asks for more efficient enumeration of nearly
optimal duplication reconciliations. This is a 2011 algorithmic question with
a specific stated bottleneck. The draft addresses the original binary
vertex-map model over unrestricted tree sizes and strengthens the result to
nonnegative integer duplication weights.

The earlier GDL batch in PR #21 addresses Doyon's edge/vertex cell model and
provides linear-delay explicit-map output. Those results do not establish the
logarithmic amortized succinct bound proposed here.

## Primary sources examined

1. Taoyang Wu and Louxin Zhang, *Structural properties of the reconciliation
   space and their applications in enumerating nearly-optimal reconciliations
   between a gene tree and a species tree*, BMC Bioinformatics 12(Suppl 9), S7
   (2011). [Publisher full text](https://link.springer.com/article/10.1186/1471-2105-12-S9-S7).
   The relevant parts are the definition of reconciliation, (D-i)/(D-ii),
   Lemma 1, Theorem 2, and the enumeration section. The canonical NMC tree is
   credited to the source and is not claimed as a new formal result.
2. Yishu Wang, Arnaud Mary, Marie-France Sagot, and Blerina Sinaimeri,
   *Efficiently sparse listing of classes of optimal cophylogeny
   reconciliations*, Algorithms for Molecular Biology 17, 2 (2022).
   [Publisher](https://doi.org/10.1186/s13015-022-00206-y).
   Its reconciliation-graph discussion gives the standard linear-in-solution-size
   delay for explicit outputs and does not supply this draft's constant-locality
   cost index for the Wu–Zhang budgeted NMC tree.

Targeted searches for subsequent logarithmic or constant-amortized nearly
optimal enumeration did not identify this precise result. This is not an
exhaustive novelty certification or author endorsement.

## Model checks

- Every internal gene vertex has two ordered children and a unique parent.
- Every species vertex is an actual root-to-vertex binary path. The proof
  permits a prefix-closed set more generally; the application and executable
  require full binary species trees.
- Separation means different species daughter branches. This includes both
  equality-triggered duplication (D-i) and shared-edge duplication (D-ii).
- Gene-leaf images are fixed. The concrete CLI checks species-leaf labels.
- The gene root may map above its LCA when unused species allow that; it may
  never map above the species root.
- Parent-of-root is represented by the root itself in Lean, with finite sets
  deduplicating it. Python represents the absent parent by `None`. Both count
  the root's changed score once.
- The locality theorem applies to arbitrary one-coordinate replacements, so
  the same index repair is justified on undo. It is independent of the budget.
- Candidate legality in the implementation is equality/nonroot testing;
  `canRaise_iff_strict` relates that guard to path ancestry.
- A low or zero remaining budget never changes stored keys. No rejected full
  map is traversed, although its local increment can be evaluated as a key.

The equal-tree example in the original enumeration discussion should not be
used as a cost oracle without checking the definition: for species and gene
trees both `[[A,B],C]`, raising the nonroot internal vertex creates a
duplication at that vertex by (D-ii) and at the root by (D-i). Thus slack one
leaves only the LCA map and slack two gives two maps. The source's informal
`Gamma_1` counting example appears to use a different slack convention or
contain an indexing error. This draft relies on its formal duplication rule,
not that informal numerical example.

## What the Lean draft covers

The five numbered paper theorems correspond to concrete path/topology
definitions, legality, complete weighted cost differences, monotonicity,
uniform five-coordinate repair, exact ordered successor semantics, decreasing
depth potential, and exact finite-traversal operation counts. The proof
library does not take any of these conclusions as a structure field or an
extra axiom.

The main enumeration bound combines these statements with the cited canonical
NMC tree and the described segment-tree implementation. Python code is not
extracted, and the fast index is not represented by the finite-filter query
specification in Lean. No machine-checked loop refinement or RAM/bit-runtime
theorem is claimed. All formal statements have source-level proofs but have
not been compiled; the requested workflow explicitly allows that draft stage.

## Independent verification

`python checks/verify.py` completed successfully on 8,568 instances and
21,369 output comparisons. It compares all Cartesian-product candidate maps
to decoded output. Its independent oracle follows literal species parent
pointers and counts D-i by image equality and D-ii by intersection of the two
explicit parent-to-child edge sets. It does not call the executable's
duplication predicate, preorder-interval ancestry test, or LCA routine. This
oracle checks both complete-map cost/budget inclusion and the cost after
each forward and undo operation. The verifier also checks local-index and
undo invariants. It includes both unit
and nonuniform weights (including zero), all gene-leaf assignments on the
selected species trees, singleton trees, omitted species, and several species
shapes. The exact operation-counter identities are checked on every run.

Challenge imports only `SuccinctGDL.Defs`, which contains model and query/
counter definitions but no result proofs. The Solution imports the proof
library and uses identical target signatures. There are no added axioms or
proof holes outside intentional Challenge placeholders. Static checks and
source review are not Lean kernel verification.

## Remaining boundaries

- Constant amortized time and logarithmic worst-case delay remain unproved.
- Printing or retaining all explicit maps costs additional time and memory.
- The RAM count treats exact integer arithmetic and identifiers as operations;
  bit complexity is not claimed.
- Horizontal transfer, soft polytomy resolution, and changes in gene topology
  require separate local-move and canonical-tree arguments.
- Specialist novelty review, Lean compilation, axiom audit, Comparator, and
  Palomar acceptance remain separate validation steps.
