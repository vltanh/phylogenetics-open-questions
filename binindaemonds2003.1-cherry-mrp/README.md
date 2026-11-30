# Exact clade support in cherry-clade MRP consensus

**Question:** `binindaemonds2003.1` — Bininda-Emonds (2003), how MRP
supertree clades relate to source-tree properties.

**Status: Partial.** The scoped results below are Claimed, with complete
source-reviewed Lean drafts and independent executable checks. Lean has not
been compiled or kernel checked. The general catalogue question remains open.

## Result and scope

All source trees have the same taxon set, at least three taxa, and every
proper nonsingleton source clade is a cherry. Sources can contain several
disjoint cherries; the remaining relationships are unresolved. This is an
unbounded class of partially resolved inputs. Source/column weights may be
arbitrary nonnegative rationals. We use standard rooted Baum–Ragan coding,
reversible binary parsimony, and a fixed state-zero artificial outgroup.

Aggregate each pair's column weight into a graph `G`, let `W` be total column
weight, and write `ν(G)` for maximum matching weight. Then:

- **All optima:** the MRP score of a tree `H` is `2W − w(cherries(H))`.
  The minimum is `2W − ν(G)`; a tree is optimal exactly when its cherries
  form a maximum-weight matching.
- **Every clade query:** for any proper `C` with at least two taxa, the
  minimum score among trees containing `C` is
  `2W − ν(G[C]) − ν(G[X\C])`. Thus its exact forcing penalty is
  `ν(G) − ν(G[C]) − ν(G[X\C])`, and zero penalty characterizes possibility
  in an optimum.
- **Strict consensus:** its nontrivial clades are exactly the pairs `e`
  with `ν(G−e) < ν(G)`. The gap is the exact cost of excluding the pair.
  No larger proper clade occurs in every optimum.
- **Binary outputs:** all these values, possibility tests and strict-consensus
  clades are unchanged when the candidate outputs must be fully binary.
  The source proof includes a binary completion avoiding any clade absent
  from the coarsest matching tree.

The result includes a practical exact solver. It needs one classical weighted
matching call for an optimum, two for a fixed clade query, and at most
`1 + floor(n/2)` for the strict consensus. With the documented cubic matching
implementation these are `O(n³)` and `O(n⁴)` arithmetic-operation bounds,
plus input aggregation. Matching algorithms are credited background.

## Run the solver

Requires Python 3.11+ and the dependencies in `checks/requirements.txt`.
NetworkX 3.7 was used; rational inputs are converted to exact integer weights
before blossom optimization.

```sh
python -m pip install -r checks/requirements.txt
python checks/solve.py checks/example.json
python checks/verify.py
python lean/scripts/sync_targets.py --check
python checks/package.py --check
```

Each source lists disjoint cherries and a rational-string weight. Unlisted
taxa remain present as unresolved leaves, so this interface represents fully
sampled trees rather than partial-taxon trees. Taxon names are strings;
queries are proper clades with at least two distinct input taxa. Output
contains an optimal Newick tree, exact strict consensus, clade forcing and
pair exclusion penalties, and best trees containing queried clades.

For the supplied five-taxon example, weights are `w_ab=3`, `w_ac=w_bd=2`
and `w_de=1/2`. The optimum score is **11**. Cherries `ac` and `bd` are forced;
the most frequent source cherry `ab` is excluded by every optimum and costs
`1/2` extra to force. The unsupported larger clade `{a,c,e}` is possible in
an optimum but absent from strict consensus. Such minority/unsupported-clade
phenomena are known in general; the contribution here is the exact
characterization and penalties for the stated source class.

## Deliverables

| Path | Content |
|---|---|
| `docs/paper.pdf`, `docs/paper.tex` | Five-page draft paper and source |
| `lean/CherryMRP/` | Literal edge-change parsimony, profile aggregation, matching, hierarchy and binary proofs |
| `lean/palomar/CherryMRP/` | Independent Mathlib-only Challenge/Solution, Comparator config and v0.4 metadata |
| `checks/solve.py` | Exact weighted-matching MRP implementation |
| `checks/verify.py`, `checks/report.json` | Independent literal-parsimony enumeration and recorded checks |
| `RESEARCH.md` | Repository/literature audit, priority and remaining work |
| `VERIFICATION.md` | Precise verification status and paper-to-Lean map |
| `SUBMISSION.md`, `submission/` | Prepared Palomar bundle, hashes and validation instructions |

The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`.
The archive is prepared for review/submission; no external Palomar submission
or acceptance is asserted.

## Verification boundary

Independent checks passed on 43,808 literal pair-character scores, 784
weighted profiles, 8,319 clade queries, 4,775 exclusion queries, and 9,103
returned Newick witnesses. All rooted trees on three through six taxa were
enumerated; all `{0,1,2}` weight assignments on three and four taxa were
included. Binary candidates were checked separately.

The Lean draft derives the one/two-change pair score from actual changing
edges, rather than assuming the score identity. Canonical and independent
Palomar sources have no admissions; the Challenge intentionally contains
23 target holes. Source review and finite testing are not Lean elaboration.
The kernel, Comparator and NanoDa checks remain pending, as documented in
`SUBMISSION.md`.
