# Two-source central-leaf stability for neighbor joining

This directory gives an affirmative answer to the nondegenerate, uniquely resolved form of
catalogue question `kim2019.1`, together with a stronger statement that permits source ties.
It contains a draft paper, matching Lean proof drafts, exact rational checks, and a Palomar
source package. **The Lean sources have been reviewed mathematically but have not been
compiled. Kernel verification, Comparator, NanoDa, independent human review, and submission
remain pending.**

Kim et al. ([2019, §4.1, p. 479](https://doi.org/10.1007/s11538-018-0444-0)) asked whether
two central-leaf topologies excluded under balanced minimum evolution are also excluded under
neighbor joining (NJ) when the fifth taxon is a linear mixture of two original taxa.
Zhang et al. ([2024](https://doi.org/10.1101/2024.10.18.619141)) subsequently developed the
five-taxon admixture-cone analysis and left source-tree stability as a further direction.
Our claim concerns the central leaf and the original quartet, with the precise scope below.
Historical priority remains subject to further literature and human review.

## Result

Let `S` be any symmetric four-taxon matrix with zero diagonal. Let its first two taxa be the
parents, with `S₁₂ > 0`, and form the fifth row by

\[
D_{5i}=h+tS_{1i}+(1-t)S_{2i},\qquad 0<t<1.
\]

The remaining original distances and `h` can be arbitrary real numbers. In particular, the
result includes positive nonadditive dissimilarities and any nonnegative common pendant offset.

**Every five-taxon NJ output in which taxon 5 is central restricts to a minimizing quartet of
the original four-taxon matrix.** Here central means that taxon 5 is the only leaf outside the
two cherries. Every first-stage NJ tie is allowed. If the original quartet is unique, the two
alternate central topologies are therefore impossible. The two parents cannot themselves
form a cherry in any central-leaf output.

The proof uses actual NJ pair selection and the reduction
`Dᵤₖ = (Dᵢₖ + Dⱼₖ − Dᵢⱼ)/2`. Four algebraic certificates show that any first crossing cherry
forces the matching original quartet. Two further identities exclude the source-source
cherry in either possible order. This covers all six central-leaf NJ histories.

The two-parent condition has a sharp obstruction at three parents. For

\[
S_* = \begin{pmatrix}
0&23&28&37\\23&0&50&24\\28&50&0&28\\37&24&28&0
\end{pmatrix},\qquad
D_{5i}=\frac{S_{1i}+S_{2i}+S_{3i}}3,
\]

the five-taxon matrix is a strict metric. The original quartet sums are `51, 52, 87`, so
`12|34` is unique. Five-taxon NJ uniquely first joins `24`; the reduced quartet sums are
`43, 44, 44`, giving `((1,3),5,(2,4))`. Thus central-leaf stability fails. The proof also
covers every positive rescaling `cS*` and every nonnegative added pendant offset `h`.

### Boundaries

The theorem is for five taxa and two contributing parents with positive parent distance.
It does not cover zero parent distance, one-parent endpoints, nonlinear admixture, or general
numbers of taxa. Rogue behavior with the fifth taxon in a cherry remains possible. If the
original quartet scores tie, preservation means membership in the set of minimizing
quartets; it need not match a separate arbitrary tie breaker.

## Paper and Lean alignment

The [paper source](docs/paper.tex) gives the same assumptions and proofs as the Lean drafts.
The [definitions](lean/CentralAdmixture/Defs.lean) include the actual `Q` criterion, NJ reduction,
and the six possible central-leaf histories. The [proofs](lean/CentralAdmixture/Main.lean) use
finite arithmetic and the displayed polynomial identities. No NJ consistency or BME theorem
is assumed as an external lemma.

| Paper result | Lean declarations in `CentralAdmixture` |
| --- | --- |
| Lemma 1: four-taxon NJ and complementary pairs | `four_pair_iff`, `four_complement_iff` |
| Lemma 2: crossing-pair certificates | `first13_certificate`, `first24_certificate`, `first14_certificate`, `first23_certificate` |
| Lemma 2: source optimality and strict gap | `first13_optimal`, `first24_optimal`, `first14_optimal`, `first23_optimal` |
| Lemma 3: excluding the source-source cherry | `sources_not_first`, `sources_not_second` |
| Theorem 4: central-leaf preservation | `sources_not_central`, `central_preserves_quartet` |
| Corollary 5: unique source quartet | `unique_quartet_preserved` |
| Corollary 6: parent-sister source quartet | `source_cherry_forces_noncentral` |
| Theorem 7: strict-metric three-parent obstruction | `three_parent_metric`, `three_parent_source_unique`, `three_parent_first_unique`, `three_parent_second_strict`, `three_parent_rogue` |
| Theorem 8: positive scaling and pendant family | `three_parent_family` |

## Verification status

Completed checks:

- Mathematical review of the algebra, six-history NJ bridge, and explicit counterexample.
- Exact rational checks of 1,000 two-parent cases, four comparison identities, the strict-metric
  counterexample, and nine scaling/pendant instances, using [checks/verify.py](checks/verify.py).
- Static equality of the Challenge's shared definitions and all 22 Challenge/Solution/library
  statement signatures, using [check_package.py](lean/scripts/check_package.py).
- Static absence of `sorry`, `admit`, `native_decide`, or new axiom declarations in the library
  and Solution. The Challenge contains exactly 22 intentional theorem holes.

These checks do not establish that Lean accepts the proof scripts. No Lean build, elaborated
axiom audit, Comparator, or NanoDa run was performed, as requested. The following mechanical
steps remain available to the maintainer:

```sh
python3 checks/verify.py
python3 lean/scripts/check_package.py
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/CentralAdmixture/comparator.json
```

The last four commands have not been run. Lean and Mathlib are pinned to `v4.37.0-rc1`, with
the dependency revisions recorded in `lean/lake-manifest.json`. The supplied configuration
permits only the usual standard axioms; the actual elaborated dependencies have not been
audited. Exact rational examples supplement the algebraic proof rather than establish the
universal statement.

## Palomar package

The project path is `kim2019.1-central-admixture-stability/lean`.

| File | Role |
| --- | --- |
| [Challenge.lean](lean/palomar/CentralAdmixture/Challenge.lean) | Standalone statements and copied definitions; imports only Mathlib |
| [Solution.lean](lean/palomar/CentralAdmixture/Solution.lean) | Exact statement signatures, proved by the library draft |
| [comparator.json](lean/palomar/CentralAdmixture/comparator.json) | All 22 targets and standard-axiom allowlist |
| [formalization.yaml](lean/palomar/CentralAdmixture/formalization.yaml) | v0.4 registry metadata and result alignment |
| [Audit.lean](lean/scripts/Audit.lean) | Deferred elaborated axiom audit |

This is a complete source package for review and later mechanical verification. It has not
been submitted to Palomar and does not assert acceptance or completed kernel verification.
Rebuild the paper with `latexmk -pdf paper.tex` in `docs/` when a TeX installation is available.

## Credits and license

The-Anh Vu-Le directed the work. OpenAI Codex (GPT-6 Astra Pro) agents developed the proof,
reviewed its mathematics, and wrote the Lean draft, paper, and package. No independent human
review is recorded. Detailed provenance is in `formalization.yaml`.

Apache-2.0, as in the repository [LICENSE](../LICENSE).
