# Exact clade support in cherry-clade MRP consensus

Partial result for [binindaemonds2003.1](../../../questions/binindaemonds2003.1.json).

## Result and scope

All source trees have the same taxon set, at least three taxa, and every
proper nonsingleton source clade is a cherry. Sources can contain several
disjoint cherries. The remaining relationships are unresolved. This is an
unbounded class of partially resolved inputs. Source/column weights may be
arbitrary nonnegative rationals. We use standard rooted Baum–Ragan coding,
reversible binary parsimony, and a fixed state-zero artificial outgroup.

Aggregate each pair's column weight into a graph `G`, let `W` be total column
weight, and write `ν(G)` for maximum matching weight.

- **All optima**. The MRP score of a tree `H` is `2W − w(cherries(H))`.
  The minimum is `2W − ν(G)`. A tree is optimal exactly when its cherries
  form a maximum-weight matching.
- **Every clade query**. For any proper `C` with at least two taxa, the
  minimum score among trees containing `C` is
  `2W − ν(G[C]) − ν(G[X\C])`. Thus its exact forcing penalty is
  `ν(G) − ν(G[C]) − ν(G[X\C])`, and zero penalty characterizes possibility
  in an optimum.
- **Strict consensus**. Its nontrivial clades are exactly the pairs `e`
  with `ν(G−e) < ν(G)`. The gap is the exact cost of excluding the pair.
  No larger proper clade occurs in every optimum.
- **Binary outputs**. All these values, possibility tests and strict-consensus
  clades are unchanged when the candidate outputs must be fully binary.
  The source proof includes a binary completion avoiding any clade absent
  from the coarsest matching tree.

Computing the minimum and support values requires one classical weighted
matching call for an optimum, two to force a fixed clade, and at most
`1 + floor(n/2)` for the strict consensus. With the documented cubic matching
implementation these are `O(n³)` and `O(n⁴)` arithmetic-operation bounds,
plus input aggregation. Exclusion witnesses reuse the optimum and deletion tests.

## Run the solver

Requires Python 3.11+ and the dependencies in `checks/requirements.txt`.
The solver scales rational inputs to exact integer weights before blossom optimization.

```sh
python -m pip install -r checks/requirements.txt
python checks/solve.py checks/example.json
python checks/verify.py
python lean/scripts/sync_targets.py --check
python checks/package.py --check
```

Each source lists disjoint cherries and an integer or rational-string weight. Unlisted taxa remain present as unresolved leaves. Taxon names are strings. Queries are proper clades with at least two distinct input taxa. The solver returns an optimal tree, a binary optimum, strict consensus and both clade penalties. The binary witnesses for a query attain the constrained minima with and without the clade. A larger proper clade always has zero exclusion penalty.

For the supplied five-taxon example, weights are `w_ab=3`, `w_ac=w_bd=2`
and `w_de=1/2`. The optimum score is **11**. Cherries `ac` and `bd` are forced.
The most frequent source cherry `ab` is excluded by every optimum and costs
`1/2` extra to force. The unsupported larger clade `{a,c,e}` is possible in
an optimum but absent from strict consensus.

## Deliverables

| Path | Content |
|---|---|
| `docs/paper.pdf`, `docs/paper.tex` | Paper and source |
| `lean/CherryMRP/` | Literal edge-change parsimony, profile aggregation, matching, hierarchy and binary proofs |
| `lean/palomar/CherryMRP/` | Independent Mathlib-only Challenge/Solution, Comparator config and v0.4 metadata |
| `checks/solve.py` | Exact weighted-matching MRP implementation |
| `checks/verify.py`, `checks/report.json` | Independent literal-parsimony enumeration and recorded checks |
| `RESEARCH.md` | Source question and related work |
| `VERIFICATION.md` | Precise verification status and paper-to-Lean map |
| `SUBMISSION.md`, `submission/` | Prepared Palomar bundle, hashes and validation instructions |

## Verification

With a fixed zero outgroup and complete pair characters, Lean derives the parsimony score by minimizing changing edges. The unrestricted optimum, deletion test and strict consensus permit rational signed pair weights. The forcing and binary conclusions use nonnegative weights. The executable treats the latter regime.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/CherryMRP/comparator.json
```
