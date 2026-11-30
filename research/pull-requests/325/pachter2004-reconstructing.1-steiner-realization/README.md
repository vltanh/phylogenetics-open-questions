# Finite reduction for Steiner multiweight realization

**Question:** `pachter2004-reconstructing.1`  
**Status: Claimed** — a finite witness transport theorem, with a clearly scoped,
source-reviewed Lean draft. **No Lean compilation or Palomar run was performed.**

Pachter and Speyer's 2004 generalized Hakimi–Yau problem asks for a graph of
least total edge length realizing an `m`-distance map. Their original input is
on `X^m`, including repeated arguments; it supplies every terminal-subset
Steiner weight through size `min(m, |X|)`.

## Result

For any finite family of demands `A`, put

```
s = |X| + sum_A (|A| - 2).
```

Every realization has another with at most **`s + s^4` vertices**, exactly the
same demanded Steiner values, and no greater total edge length. The proof
protects the branch sites of one optimal connector per demand, then applies the
**published** pairwise construction of Krauthgamer, Nguyen and Zondiner (2014).
The new step proves both directions of Steiner preservation from literal
recursive connector trees. It does not assume a Steiner sparsifier.

The graph application gives an exact, finite optimization algorithm using
rational linear programs. It is expensive; no practical polynomial-time
reconstruction algorithm is claimed. For the explicit original input,
polynomial-size certificates can be checked using the **published** exact
Steiner dynamic program. The general bounded-length decision problem, allowing
`m=2`, is NP-complete by **published** pairwise hardness. Fixed `m≥3` hardness
is not established here.

## What is formalized

The Lean source proves the witness count, recursive cost monotonicity and
equality, protected-set bound, exact transport, and finite reduction with a
visible pairwise-only background hypothesis. It also proves the elementary
exponential-versus-table-size inequality used by the complexity discussion.

The graph-to-witness interpretation, the published pairwise graph theorem,
rational LP facts and computational complexity applications are explained in
the paper and **are outside this Lean target**. This is not an end-to-end
kernel-checked proof of an NP-completeness theorem. See
[the exact alignment and trust boundary](docs/FORMAL_ALIGNMENT.md).

The independent Palomar Challenge repeats the definitions; it does not import
the Solution. The library and Solution have no `sorry`, `admit` or custom
axioms. The Challenge has four expected target holes. Compilation was omitted
as requested, so source review must not be described as kernel verification.

## Contents

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Prior-work audit](docs/PRIOR_WORK.md), including the repository exclusion
  record and primary literature distinctions.
- [Formal scope and theorem mapping](docs/FORMAL_ALIGNMENT.md).
- [Lean source](lean/SteinerRealization/Main.lean), independent
  [Challenge](lean/palomar/SteinerRealization/Challenge.lean),
  [Solution](lean/palomar/SteinerRealization/Solution.lean),
  [Comparator configuration](lean/palomar/SteinerRealization/comparator.json),
  and [formalization metadata](lean/palomar/SteinerRealization/formalization.yaml).
- [Source package for Palomar](submission/palomar-source.zip), with an inventory
  and hashes. It has not been submitted.
- [Exact realization enumerator](checks/exact_realization.py) for small cases;
  it reports a bounded search honestly if a smaller vertex cap is supplied.
- [Stronger research checkpoint](docs/MATHEMATICAL_CHECKPOINT.md), explicitly
  **Partial and unformalized**, with a possible sharper direct path-union bound.

## Reproduce the completed checks

```sh
python checks/check_exact_realization.py
python checks/check_sparsification.py
python lean/scripts/sync_challenge_defs.py --check
python checks/check_package.py
```

The recorded exhaustive run covered 2,376 graphs, 34,224 demanded values and
51,679 path pieces, with 248 degree-two suppressions. Exhaustive connector
search agreed with an independent exact Steiner dynamic program. The six exact
LP fixtures cover rational solutions, singular systems, hidden Steiner sites
and infeasible topologies. These checks support the argument; they are not a
proof of a universal statement.

For a tiny globally certified example:

```sh
python checks/exact_realization.py checks/pair.json --max-vertices 2
```

It returns one edge of length `7/3`, meeting the input's global lower bound.
Omitting `--max-vertices` runs the finite algorithm with the proved bound;
this may be computationally prohibitive.

## Prior work and remaining work

The selection audit found no earlier exact question directory or PR among 285
PRs and the audited branch inventory. Pairwise existence, the fourth-power
pairwise bound, pairwise hardness and the Steiner dynamic program are all old
results and are credited in the paper. Related graphlike-multiweight results
do not establish the inspected unrestricted hidden-vertex optimization target.
Novelty remains subject to specialist review.

The next useful work is a smaller bound, a practical solver, higher-order
fixed-parameter hardness, and a full graph-level formalization. No catalogue
status is changed by this directory.
