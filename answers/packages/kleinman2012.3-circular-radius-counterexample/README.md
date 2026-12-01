# Split separation does not determine the recovery radius of circular systems

**Result status: Claimed.** The five-taxon counterexample is a claimed refutation of Conjecture 3.6.9. The canonical criterion attains radius 1/3 and no exact-support method can do better on that family.

The pinned Lean build, all eight original Comparator targets, NanoDa and the default Lean kernel pass. An enforcing audit covers all 4,208 declarations of the 85 library modules and Solution. This is our unpublished Claimed result; it is not a verified literature answer.

This directory addresses `kleinman2012.3`, Conjecture 3.6.9 of
[Kleinman's 2012 thesis](https://escholarship.org/uc/item/6cp9n3nj).
The conjecture predicts that the infinity-norm recovery radius of a
permutation-closed family of circular split systems is half its minimum
directed split difference.

The [paper](docs/paper.pdf) gives a **five-taxon counterexample with optimal
radius $1/3$, although the conjectured value is $1/2$**. The result also
rules out interpreting the conjecture as a claim about the best possible
method: no reconstruction rule can exceed $1/3$ on this family, even on
strict metric observations.

Verification was completed on 1 December 2026 with Lean `v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Only `propext`, `Classical.choice` and `Quot.sound` occur in the library audit. See [the audit](docs/AUDIT.md) and [the measured verification record](checks/integration-verification.json). External specialist review and Palomar submission have not been performed.

## The family and the criterion

Let $X=\{1,2,3,4,5\}$, and let $\mathcal P$ contain all five trivial splits.
Take the full permutation orbit of

$$
S_* = \mathcal P\cup\{12\mid345,\;123\mid45,\;34\mid125\}.
$$

This orbit has 30 distinct systems. Every member contains eight splits,
including an incompatible pair, and has exactly two compatible unoriented
Hamilton tours. For each system, average the two half-tour lengths:

$$
L_S(D)=\frac1{|\Gamma(S)|}\sum_{C\in\Gamma(S)}
       \frac12\sum_{\{x,y\}\in E(C)}D_{xy}.
$$

The balanced tour-average construction is credited background
([Levy–Pachter](https://doi.org/10.1016/j.aam.2010.09.002)). Here it is
normalized to the ordinary total split weight, strictly consistent on every
positive input from the family, and invariant under every taxon relabelling.

The system

$$
U_* = \mathcal P\cup\{12\mid345,\;234\mid15,\;34\mid125\}
$$

differs from $S_*$ in one split. The family therefore has minimum directed
split difference one.

## Exact radius and the obstruction for every method

For a linear criterion with coefficient vectors $a_S$, define

$$
v_{SU}=a_U-a_S,\qquad
H_{SU}=\sum_{s\in S}v_{SU}\cdot\delta_s,\qquad
N_{SU}=\lVert v_{SU}\rVert_1.
$$

When every true-split gap is nonnegative and $N_{SU}>0$, the exact radius
over arbitrary real coordinate errors is

$$
R=\min_{S\ne U}\frac{H_{SU}}{N_{SU}}.
$$

The Lean library proves both directions of this characterization, including
the sharp sign-vector construction. On the entire 30-system family the
exact certificates give $N_{SU}\le3H_{SU}$. Equality occurs at

$$
N_{S_*U_*}=3/2,\qquad H_{S_*U_*}=1/2.
$$

The lower proof covers all positive real split weights and all admissible
real errors, rather than a finite sample of weights.

A separate construction establishes the stronger upper bound for every
exact-support recovery rule. Give every present split weight one, except:

| True system | Exceptional weights |
|---|---|
| $S_*$ | $w_{1\mid2345}=4/3$, $w_{34\mid125}=5/3$ |
| $U_*$ | $w_{4\mid1235}=4/3$, $w_{12\mid345}=5/3$ |

The resulting metrics have minimum split weight one and are exactly
$2/3$ apart in infinity norm. Their midpoint is a strict metric, exactly
$1/3$ from both. A method with any larger radius would have to return both
distinct systems on that same input. At the midpoint the canonical score
has both systems as global minimizers, with value $37/4$.

This concerns exact identification within the specified family. The known
neighbor-net guarantee instead returns a compatible circular ordering whose
full split system contains the true support; the two witnesses share such
an ordering. The results therefore do not conflict.

## Proof and submission layout

The [Challenge](lean/palomar/CircularRadius/Challenge.lean) imports only
Mathlib and copies the complete genuine [definitions](lean/CircularRadius/Defs.lean).
The [Solution](lean/palomar/CircularRadius/Solution.lean) proves identical
statements from the library. Its eight targets are:

| Target | Content |
|---|---|
| `pair_radius_iff` | Exact threshold for one score comparison. |
| `linear_radius_iff_ratios` | Complete family characterization by signal/L1 ratios. |
| `normalized_length` | Correct ordinary split length for all real weights. |
| `canonical_exact_third_radius` | Exact radius $1/3$ of the canonical criterion. |
| `midpoint_error_bounds` | The common strict input is within $1/3$ of both sources. |
| `midpoint_scores` | Both boundary scores equal the global minimum $37/4$. |
| `no_reconstruction_above_third` | Universal strict-metric upper bound. |
| `circular_radius_counterexample` | Actual orbit, literal tour average, consistency, invariance, exact radius and minimum split difference. |

Auxiliary declarations verify orbit completeness, circularity, incompatible
splits, raw/table coefficient equality, all real-parameter certificates,
the strict metric inequalities and attainment of boundary distances.
Only the independent Challenge contains intentional proof placeholders. The original 45 theorem statements and mathematical definition bodies are preserved. Finite proofs use kernel reduction in a linear module chain, with proved permutation-universe, twelve-tour and compatible-tour table bridges. Relabelling uses a proved bit-mask action, five checked star transpositions and permutation induction. These are implementation repairs of the same constructions and certificates.

## Reproduction

The exact replay uses only Python's standard library:

```sh
python3 checks/verify.py --write-report
python3 checks/source_audit.py
python3 lean/scripts/sync_challenge_defs.py --check
```

The [recorded report](checks/verification.json) contains 30 systems, 12
unoriented tours, 450 normalization/consistency checks, 870 ordered-pair
radius certificates and 3,600 permutation/system checks. A second tour
enumeration independently removes rotations and reversals. The midpoint,
all strict triangle inequalities and its exact global minimum are checked
without an optimizer or floating-point arithmetic.

Lean and Mathlib are pinned to `v4.37.0-rc1`. These checks passed:

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/CircularRadius/comparator.json
```

The Palomar bundle is in
[`lean/palomar/CircularRadius/`](lean/palomar/CircularRadius/), including
registry metadata and Comparator configuration. Use `drafts/kleinman2012.3-circular-radius-counterexample/lean` in the integrated repository, or `lean/` after unpacking the standalone archive.

The PDF was rebuilt with Tectonic and every page visually inspected. The standalone [submission archive](submission.zip) includes the paper, all Lean sources, checks, pinned metadata and [license](LICENSE). Run `python3 checks/package.py --check` to verify its deterministic contents and [checksum](submission.sha256).

## Scope, priority and credits

The general ratio theorem permits unrestricted real coordinate errors.
The concrete universal upper bound explicitly uses a strict metric, so the
counterexample has no metric-domain qualification. The proposed larger-taxon
extension is recorded only in the
[research checkpoint](docs/RESEARCH_CHECKPOINT.md).

The [source review](docs/SOURCES.md) records the original conjecture,
credited literature and prior-work search. No earlier treatment of this
specific obstruction was found; independent priority confirmation and human
peer review remain pending.

The-Anh Vu-Le directed the research. OpenAI Codex developed the argument,
performed exact computations and independent agent reviews, and prepared
the paper, formalization and submission files. The ongoing integration repaired and compiled the original proof, audited all declarations and checked the exported solution. See [credits](docs/CREDITS.md).

## License

Apache-2.0 ([license](LICENSE)).
