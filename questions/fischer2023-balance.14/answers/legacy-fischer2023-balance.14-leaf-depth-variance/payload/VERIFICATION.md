# Verification record

**Mathematical status: Claimed. Formal status: the pinned Lean build and all 24 Solution and library axiom checks passed.**

The paper's claims cover every positive leaf count under both Yule and PDA laws. Finite checks complement the stated proofs; they do not establish the results for arbitrary leaf counts.

## Actual objects and proof scope

The Yule development starts with a literal one-leaf ordered binary tree. It expands each leaf in turn and retains multiplicities of growth histories. The depth-list experiment is proved to be the image of those actual tree histories. After $k$ splits, every history has $k+1$ leaves and the history list has length $k!$, yielding the normalized uniform leaf-choice experiment. Polynomial increment certificates then give the two actual moments and the variance formula.

The PDA development recursively lists ordered full binary trees by positive root splits. `planeTrees_complete`, `mem_planeTrees_iff`, and `planeTrees_nodup` establish exhaustive, duplicate-free support. `planeTrees_count` identifies the normalizing Catalan weight. Root grafting gives the actual $S,Q$ moment equations, and strong induction on leaf count identifies all nine moments with the finite coefficient table. Zero-leaf endpoints vanish, so the uniqueness induction never assumes the conclusion at the current size.

The Lean probability experiment is uniform on ordered trees. Its equivalence, for order- and label-invariant statistics, with the labelled PDA law is the standard shape-weight argument given in the paper: a shape with $s$ symmetry vertices has $2^{n-1-s}$ plane representations and $n!/2^s$ labelled representations. A separate type and probability law for labelled trees are **not formalized**. No Lean theorem takes a proposed variance or final moment equation as a hypothesis.

The Python evaluator uses the same displayed rational formulas. Its equivalence to compiled Lean and its operation count are not extracted-program or formal cost-semantics results. The claimed $O(n)$ bound counts rational arithmetic operations, not growing integer bit complexity.

## Checks executed

| Check | Result |
|---|---|
| Independent unordered-shape enumeration | All 19,767 shapes with 1–16 leaves; 32 exact model/size variance comparisons; both probability normalizations at every size |
| Independent literal PDA table check | 9 graft-polynomial identities, 9 `rootUpdate` alignments, 9 Laurent-kernel recurrence identities, 9 zero constant terms |
| Literal Yule polynomial certificates | 13 generator-chain identities, 2 decompositions, 10 compact paper-polynomial matches, 13 initial values |
| Interface statements | All 24 Challenge/Solution theorem headers match the library statements literally |
| Independent definition snapshot | All 91 primitive definitions/abbreviations/inductives match the library literally; Challenge imports only Mathlib |
| Definition dependency screen | No reference to any proof-library theorem, including helper theorems, occurs in the independent snapshot |
| Admission/source scan | Zero `sorry`, `admit`, custom `axiom`, `unsafe`, or `native_decide` tokens in uncommented proof-library/Solution source |
| Metadata | Validated against the bundled official Palomar v0.4 JSON schema |
| Lean and Mathlib | Pinned Lake build passed for the library and Palomar targets |
| Compiled axiom audit | All 24 Solution targets and their 24 library counterparts use only `propext`, `Classical.choice`, and `Quot.sound` |

Results from the arithmetic checks are recorded in `checks/verification-results.json`, `checks/pda-table-results.json`, and `checks/yule-certificate-results.json`. The PDA checker was written by an independent review agent and uses exact standard-library rational polynomial arithmetic. The Yule checker uses Sympy only for the finite polynomial comparisons; the evaluator and enumeration need no external Python dependency.

Source review also checked the root graft identities, simultaneous strong-induction argument, relevant pinned Mathlib APIs, and consistency of the independent target definitions. The snapshot scanner is a source-level dependency check, not an elaborated dependency or axiom audit.

## External verification

Comparator and NanoDa replay, peer review, and Palomar submission remain pending.

The independent Challenge intentionally contains exactly 24 target `sorry` holes. The Solution and proof library contain none. Comparator's `definition_names` is empty: every definition is fixed, with no definition-hole exceptions. Its permitted axioms are the standard `propext`, `Quot.sound`, and `Classical.choice`; `checks/audit_axioms.py` checks this set against the compiled library.

## Reproduction

```sh
python3 checks/verify.py
python3 checks/verify_pda_tables.py
python3 checks/verify_yule_certificates.py
python3 checks/package.py
```

For the last two commands, install `checks/requirements-validation.txt`. Follow [SUBMISSION.md](SUBMISSION.md) for downstream Lean checks and deterministic archive regeneration.
