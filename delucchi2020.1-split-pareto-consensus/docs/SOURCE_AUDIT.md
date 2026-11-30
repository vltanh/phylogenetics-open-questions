# Source, alignment and scope audit

Review date: 29 November 2026, America/Chicago. Question: `delucchi2020.1`.

**Status: Claimed.** The original associative-only version was Partial. The
revision adds the extension obstruction under the explicit split-refinement
convention below, answering both alternatives. Kernel verification and human
peer review remain pending.

## Original question and conventions

Primary source: E. Delucchi, L. Hoessly and G. Paolini, *Impossibility results on
stability of phylogenetic consensus methods*, Systematic Biology 69(3) (2020),
557–565, [DOI](https://doi.org/10.1093/sysbio/syz071),
[accepted author manuscript](https://cris.unibo.it/retrieve/12cc82cf-8909-4481-b373-51cb9ebf3858/Consensus_methods.pdf).

Section 1.1 identifies a rooted phylogenetic tree with its hierarchy of clusters:
all singletons and the full taxon set, no empty cluster, and pairwise laminarity.
This is the model formalized by `IsTree`, including unresolved trees and roots
with two children. Section 1.3 defines regularity as unanimity, anonymity and
neutrality. Definition 2.6 requires the entire profile consensus to agree with
incremental aggregation of a prior consensus and the remaining input.

Section 3, direction 1, proposes preserving single edge splits in place of rooted
triples, together with extension stability for splits or associative stability.
Its splits are bipartitions of the original taxon set obtained by deleting an
edge. The formal `HasSplit H A` therefore tests that both sides are nonempty and
that `A` or its actual complement is a cluster. It does not add an outgroup or
mistake equality of splits for equality of rooted clusters.

The construction gives regularity and the full associative law on all finite
nonempty taxon sets, with exact equality of output splits and common input
splits. Its five-taxon example disproves extension stability for this construction.
The revision separately answers the general extension branch, as follows.

Split extension stability is defined by inclusion of the ordinary split set of
the lower-profile consensus in the split set of the restricted upper-profile
consensus. This is Definition 2.1 with its rooted-cluster order replaced by split
refinement. The definition still quantifies a coherent method on all nonempty
subsets. The outgroup construction adds a new root above the old tree and a new
leaf `o`; extraction orients all edge splits away from `o`. These actual hierarchy
maps preserve trees, compose to the identity, and commute with restriction and
taxon relabellings fixing `o`. They turn any regular split-extension method into
a regular rooted-extension method of the same profile length.

DHP Theorem 2.4 supplies the external rooted impossibility, including the
five-taxon binary-input obstruction for every positive even profile length. An
outgroup raises five taxa to six and preserves binary input trees. This yields
the six-taxon split-extension impossibility, without requiring split Pareto.
The source itself discusses the standard outgroup technique immediately before
its first future direction; that technique and the rooted obstruction are
explicitly credited, rather than presented as independently new results.

The associative impossibility in DHP assumes rooted-triple Pareto; its outgroup
interpretation involves corresponding quartet information. The present
associative construction preserves full-set edge splits and demonstrably fails
rooted-triple Pareto, so the two conclusions are compatible.

## Later work and duplicate screen

Primary later source: M. Fischer and M. Hendriksen, *A survey of the monotonicity
and non-contradiction of consensus methods and supertree methods*, Discrete
Applied Mathematics 368 (2025), 1–17,
[DOI](https://doi.org/10.1016/j.dam.2025.02.007),
[arXiv author version v4](https://arxiv.org/pdf/2102.04502).

The survey's regular refinement-stable and non-contradictory construction in
Theorem 3.18 is an exceptional-profile modification of strict consensus. It does
not supply the small-side occurrence/large-side unanimity formula or the exact
split-intersection and arbitrary batching result proved here. The no-invented-
cluster property in this package implies the survey's non-contradiction axiom;
the terminology and existing framework are credited.

The screen covered the original question, the 2025 survey and its relevant
consensus discussion, targeted searches for associative rooted consensus with
common splits or cardinality-oriented sides, and the repository's prior PR index
and Git history for `delucchi2020.1` and matching consensus terminology. No prior
attempt or matching result was found in that scope. This is a scoped literature
and repository screen, not an exhaustive proof of priority.

## Mathematical review

The independent parent agent reviewed the following points against the source
and actual definitions:

- common ordinary splits are compatible; small compatible sides are laminar,
  including equal-size complementary halves;
- a unanimous cluster is compatible with every retained cluster, proving full
  hierarchy closure;
- output split support is exactly universal input support, including the
  harmless empty/full extension used internally for the algebra;
- occurrence and support conditions flatten over arbitrary nonempty dependent
  batches, giving the original full-profile law;
- taxon transport commutes with complements and cardinality; surjective profile
  reindexing proves both anonymity and repetition invariance;
- refinement monotonicity, no invented clusters, the semilattice partial order
  and the greatest-lower-bound law;
- all three examples use actual hierarchies; the restriction example is induced
  by a literal embedding of four taxa into five;
- the reference implementation matches the mathematical formula and deduplicates
  each split within an input, as required when a binary root supplies both sides.
- the new outgroup maps use actual finite clusters and complements, yield valid
  rooted trees, and commute with literal nonempty-cluster restriction;
- the method transfer proves full regularity and rooted extension stability from
  split extension stability, with the external source obstruction applied only
  after that implication has been proved.

The Lean source follows these arguments. Key Mathlib finite-set mapping,
cardinality, complement and surjection interfaces were checked against available
source. Complete proof drafts are present, with no custom axioms, admissions,
`native_decide` or unsafe declarations in the proof library or Solution. This
review did not invoke Lean and does not establish successful elaboration or
kernel acceptance.

## Formal alignment

The paper's Section 7 maps the mathematical statements to declarations and sources.
`Challenge.lean` imports only Mathlib and contains a byte-exact copy of the whole
definitions module. `Solution.lean` imports the actual proof library. Twenty-five
selected theorem signatures agree across the library, Challenge and Solution,
including their ambient finite-taxon variables; all are listed in the Comparator
configuration and metadata. The Challenge's 25 proof placeholders are intentional.

`checks/source_audit.py` and `lean/scripts/sync_challenge_defs.py --check` passed.
The `formalization.yaml` metadata passed the official v0.4 JSON schema. Permitted
axioms in configuration are a verification policy, not a completed axiom audit.
Finite `decide` proofs may require resource adjustments when compiled; no execution
resource measurement is available.

`ProfileMethod k` and its regularity/stability predicates quantify all nonempty
finite taxon types and actual injection-based restrictions. The formal
`outgroupMethod_regular` and `outgroupMethod_extension` have no impossibility
premise. `extension_obstruction_transfer` is their contrapositive, with the
established rooted obstruction as an explicit premise. DHP's integer-programming
certificate is not re-proved, and no custom axiom is introduced. The six-taxon
binary scope is an explicitly sourced paper application, not a separately
formalized finite/binary interface.

The hierarchy/graph equivalence is explicitly inherited from the original paper's
representation. Python parsing and execution, the elementary bound of `2n − 1`
clusters, and bit-operation complexity are outside the Lean claims. The uniform
construction, hierarchy-map and method-transfer theorems and finite boundary
propositions have corresponding proof drafts using actual hierarchy semantics.
The negative corollary explicitly depends on the cited rooted impossibility.

## Executed checks and remaining gates

The independent tree enumerator found `1, 1, 4, 26, 236` rooted trees on one through
five labelled taxa. It checked 56,390 ordered pairs, 13,161,898 triples with direct
batching comparisons, 112,778 taxon-permutation-generator comparisons, 311,532
refinement comparisons, and all three boundaries. The recorded output is
[`verification.json`](../checks/verification.json). The Newick implementation was
also exercised. These bounded calculations support but do not replace the
general proof.

The new map checker additionally passed 268 add/reroot identities, 267
rerooted-tree validity checks, and 11,473 restriction-commutation comparisons
through five taxa; see [`outgroup_verification.json`](../checks/outgroup_verification.json).

The manuscript was built from its LaTeX source; all PDF pages were visually
reviewed for clipping, overflow and legibility. No Lean build, kernel axiom audit,
Comparator run, NanoDa run, human peer review or Palomar submission has occurred.
