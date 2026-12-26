# Four-leaf ternary inducibility beyond ternary hosts

**Result status: Claimed.** This is our complete unpublished answer for every host bound $d>3$. The pinned Lean build, all sixteen original Comparator targets, NanoDa and the default Lean kernel pass. An enforcing audit covers all 154 public and private declarations in the five library modules and Solution; only `propext`, `Classical.choice` and `Quot.sound` occur. [Verification record](checks/integration-verification.json) · [audit](docs/AUDIT.md).

This addresses `dossouolory2019-inducibility.8`. No external Palomar submission, registry acceptance or independent human specialist review is claimed.

Let `E₄³` be the rooted tree with a cherry and two single leaves as its three root
branches. Its exact inducibility is

| Host class | Claimed exact value | Attaining sequence |
|---|---:|---|
| Maximum outdegree four | `4/7` | Complete four-ary trees |
| Maximum outdegree `d`, for every `d ≥ 5` | `18/31` | Complete five-ary trees |
| All rooted topological trees, without a uniform outdegree bound | `18/31` | Complete five-ary trees |

The already-known value for ternary hosts is `6/13`; this package addresses the
larger-degree case. It also proves the finite bounds

- `24 c(T) ≤ (4/7)(n⁴ − n)` when the maximum outdegree is four;
- `24 c(T) ≤ (18/31)(n⁴ − n)` for every rooted topological tree.

Here `c(T)` counts four-element leaf subsets inducing the target, and `n` is the
host's number of leaves. Exact counts are provided for both attaining sequences,
as are the equality constraints for the local quartics and an exact additive
identity for the finite-bound deficit.

## Proof

If the root child sizes are `nᵢ`, the number of target occurrences split at that
root is exactly

`Σᵢ C(nᵢ,2) Σ_{j<k, j,k≠i} nⱼ nₖ`.

Its moment formula reduces the asymptotic upper bound to a symmetric quartic.
For two coordinates with fixed sum, this quartic is strictly concave in their
product. Hence a minimum on a fixed-sum simplex has all positive coordinates
equal. The remaining calculation is over the integer support size `r`:

- for `18/31`, the polynomial is `(6/31)r(r−1)(r−5)(3r−13)`;
- for `4/7`, it is `(2/7)r(r−1)(r−4)(2r−11)`, with `r ≤ 4`.

Both have the required signs. The root inequality telescopes over arbitrary
finite trees. Complete four-ary and five-ary hosts attain the constants in the
limit. No numerical optimization, bounded-order enumeration, or unproved global
certificate is used in this argument.

## Paper and formal scope

The manuscript is [docs/paper.pdf](docs/paper.pdf), with source in
[docs/paper.tex](docs/paper.tex). The model in the paper and Lean is a concrete
recursive finite rooted tree. An arbitrary indexing of children provides
bookkeeping; the count is symmetric in these indices. The primitive occurrence
count explicitly enumerates `(2,1,1)` root allocations using `Nat.choose 2` and
pairs of distinct other branches, and recursively counts four-leaf selections
inside one branch. The moment recurrence is then proved from this definition.
No recurrence or quartic inequality is assumed by the main theorems.

The main statements describe the greatest ordinary density limit along valid
tree sequences whose leaf counts tend to infinity. Density is exactly
`24 c(T)/(n(n−1)(n−2)(n−3))`, not an assumed asymptotic surrogate. A separate
formal conversion from arbitrary graph encodings or quotient isomorphism classes
to the recursive model is outside this package; no such theorem is claimed.

| Result | Lean declaration(s) |
|---|---|
| Exact inducibility in degree four | `inducibility_four` |
| Exact inducibility for every `d ≥ 5` | `inducibility_ge_five` |
| Exact unrestricted topological inducibility | `unbounded_inducibility` |
| Finite upper bounds | `finite_four_bound`, `finite_universal_bound` |
| Primitive allocation to moment formula | `rootAlloc_eq_cross` |
| Nonnegative cubic correction | `cubic_nonnegative` |
| Uniform-support reduction | `smoothing_identity`, `nonnegative_of_uniform` |
| Sharp local quartics | `four_quartic`, `universal_quartic` |
| Equality support constraints | `four_zero_support`, `universal_zero_support` |
| Exact additive deficit identity | `deficit_node` |
| Complete-tree exact counts | `complete_four_count`, `complete_five_count` |
| Ordinary density convergence | `complete_four_limit`, `complete_five_limit` |

All numbered paper statements have matching library declarations. Sixteen targets
are independently restated in the Palomar Challenge and proved from the library
in Solution. Challenge imports Mathlib only and copies the definitions exactly.
Its intentional `sorry` statements are the only proof holes allowed in the package.
All 36 original theorem and lemma statements and all mathematical definitions are preserved; changes repair notation and proof elaboration. The proof follows the manuscript's allocation, smoothing, telescoping and continuity argument. See the audit for the exact boundary.

## Prior work and search record

Source and literature review refreshed on **1 December 2026**. The complete 2019 source and the 2021 follow-up were read directly.

- Dossou-Olory and Wagner, *On the inducibility of small trees* (2019),
  [DOI 10.23638/DMTCS-21-4-13](https://doi.org/10.23638/DMTCS-21-4-13),
  explicitly leave `I_d(E₄³)` unknown for `d > 3` in their introduction.
- Their *Further results on the inducibility of d-ary trees* (2021),
  [AJC 81(1), 1–24](https://ajc.maths.uq.edu.au/pdf/81/ajc_v81_p001.pdf),
  determines the matching-degree even-tree case. Its balanced-root theorem does
  not cover the zero-padded branch-size vector `(2,1,1,0,…)`; its subsequent
  fewer-branch bound does not yield these constants.
- Czabarka et al., *Inducibility of d-ary trees* (2020),
  [DOI 10.1016/j.disc.2019.111671](https://doi.org/10.1016/j.disc.2019.111671),
  supplies the general inducibility and convergence framework.
- Brosch and Puges, *Getting to the root of the problem: sums of squares for limits
  of trees* (2025), [DOI 10.1007/s10107-025-02305-1](https://doi.org/10.1007/s10107-025-02305-1),
  concerns binary hosts and does not settle this target.
- The current catalogue distinguishes this target from the rooted $Q_4$ target in `dossouolory2019-inducibility.2` and the binary five-leaf work in `.1/.3/.4`; no duplicate whole contribution was located.
- Queries included exact target notation, “four-leaf ternary inducibility”,
  the proposed constants `4/7` and `18/31`, and citations to the 2019/2021 papers,
  using both available search engines. No later exact resolution was located.
  Priority remains unconfirmed; this is a search record, not an exhaustive
  bibliographic guarantee.

## Verification and reproduction

The proof uses no computer-generated certificate. The supplementary standard-library
Python program independently checks the root allocation count against actual
leaf restrictions and implements a finite-order optimizer using child-size moments.
It is an exploratory companion, not an additional formalized algorithmic theorem.
The recorded run checked 1,408 hosts across repeated arity classes, 75,754
four-leaf restrictions, and 28,628 integer partitions of total size at most 30.
See [checks/finite_check_results.json](checks/finite_check_results.json).

```sh
python3 checks/verify.py
python3 checks/exact_finite_dp.py --arity 5 --order 20 --check
cd lean
python3 scripts/sync_targets.py --check
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/FourLeaf/comparator.json
```

Lean is pinned to `v4.37.0-rc1`, with the corresponding Mathlib commit and complete
transitive manifest copied from the requested reference layout. PDF reproduction:
the PDF was rebuilt with Tectonic and every page was visually inspected.

## Palomar package

Use this directory's `lean/` as the project root. The package includes independent
Challenge definitions, exact Solution signatures, Comparator configuration,
`formalization.yaml` metadata, the pinned toolchain and dependency manifest,
source synchronization, and axiom-audit commands. See
[SUBMISSION.md](SUBMISSION.md) for the completed local checks and archive instructions. No external Palomar submission, registry acceptance or independent human specialist review is claimed.

## Attribution

The-Anh Vu-Le is the responsible maintainer. OpenAI Codex developed and reviewed
the argument, wrote the manuscript and formalization, and prepared the computations
and packaging. The ongoing integration repaired and verified the complete proof package; see [credits](docs/CREDITS.md). No independent human verification is claimed.

The original question remains **Claimed**, since these new values are our unpublished result. The known value $I_3(E_4^3)=6/13$ is credited literature background; it does not resolve the requested $d>3$ cases.
