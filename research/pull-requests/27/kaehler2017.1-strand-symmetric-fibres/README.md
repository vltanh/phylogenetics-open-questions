# Constructive ambiguity in strand-symmetric models

**Result:** Every strictly positive, nonsingular two-taxon strand-symmetric model
whose root fails any of Kaehler's compositional asymmetry constraints belongs to an
explicit interval of indistinguishable, inequivalent models. The alternatives
converge to the original model, and the ambiguity persists after arbitrary fixed
descendant emission channels.

This addresses [`kaehler2017.1`](../questions.tsv) and advances the two-taxon part
of `kaehler2017.6`. [Kaehler's original paper](https://doi.org/10.1016/j.jtbi.2017.03.007)
already proves sufficiency of compositional asymmetry. The new work proves a
constructive obstruction at **every** exceptional interior root, rather than only
providing examples. Combined with the credited published sufficiency result, this
gives the sharp two-taxon interior threshold.

## Deliverables

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Canonical model definitions](lean/StrandFibres/Defs.lean),
  [distribution algebra](lean/StrandFibres/Algebra.lean),
  [admissibility and convergence](lean/StrandFibres/Interior.lean), and
  [four-state exceptional-locus theorem](lean/StrandFibres/FourState.lean).
- [Exact rational certificate program](checks/fibres.py),
  [example input](checks/demo.json), and [independent checks](checks/verify.py).
- [Independent Palomar Challenge](lean/palomar/StrandFibres/Challenge.lean),
  [Solution](lean/palomar/StrandFibres/Solution.lean),
  [comparator configuration](lean/palomar/StrandFibres/comparator.json), and
  [v0.4 submission metadata](lean/palomar/StrandFibres/formalization.yaml).

## Exact construction

States are ordered `A,C,G,T = 0,1,2,3`. Choose a compatible involution from:

| Root collision | Involution |
| --- | --- |
| `p₀ = p₃` | `(0 3)` |
| `p₁ = p₂` | `(1 2)` |
| `p₀ p₂ = p₁ p₃` | `(0 1)(2 3)` |
| `p₀ p₁ = p₂ p₃` | `(0 2)(1 3)` |

For original root `p` and transition matrices `A,B`, define

\[
p_i(t)=\frac{(1-t)p_i-tp_{\sigma(i)}}{1-2t},\qquad
A_{ij}(t)=(1-t)A_{ij}+tA_{\sigma(i),j},
\]

\[
B_{ij}(t)=\frac{(1-t)p_iB_{ij}-tp_{\sigma(i)}B_{\sigma(i),j}}
{(1-t)p_i-tp_{\sigma(i)}}.
\]

Take any positive `m` below all `pᵢ` and `pᵢBᵢⱼ`. Every
`0 < t < min(1/4, m/4)` preserves positivity, stochasticity, strand symmetry,
nonsingularity, and the complete observable joint probability table. Distinct
parameters in that interval are inequivalent under **all 24** hidden-state
permutations. The proof does not assume identifiability or equality of observations.

## Paper–Lean correspondence

| Paper | Declaration in namespace `StrandFibres` |
| --- | --- |
| Theorem 1: exact distribution identity | `observation_invariant` |
| Theorem 2: certified interior interval | `perturb_interior` |
| Theorem 3: pairwise inequivalence | `perturb_not_relabelled` |
| Theorem 4: every exceptional root | `exceptional_family` |
| Theorem 5: convergence to the original model | `perturb_tendsto` |
| Theorem 6: arbitrary descendant channels | `extended_observation_invariant` |
| Exact source-condition conversion | `collision_iff_not_asymmetric` |

The Challenge imports only the theorem-free canonical definition module. The
Solution independently restates all seven target signatures. The source checker
compares those signatures byte for byte against the library declarations.

## Verification status

**Source-reviewed draft; no Lean compilation or kernel comparison was run.**
The user did not require compilation. Accordingly, elaboration and kernel
acceptance remain unverified. There are no proof placeholders or custom axiom
declarations in the proof library or Solution. Only the seven intentional
Challenge holes contain `sorry`. The prepared axiom audit has not been executed.

Completed checks:

- 256 normalized positive integer-root vectors, covering every collision type
  and compositionally asymmetric examples.
- 576 exact rational alternatives: admissibility, unchanged joint probabilities,
  and inequivalence under all hidden-state permutations.
- 576 direct descendant-emission checks and two symbolic polynomial identities.
- Seven identical Challenge/Solution/library source signatures; theorem-free
  canonical definitions; valid `formalization.yaml` v0.4 metadata.
- Independent mathematical review of the perturbation and scope by other agents.
- Manuscript compiled with pdfLaTeX; all five pages rendered and visually checked.

[Machine-readable check results](checks/results.json) record what actually ran.
There has been no Palomar submission, registry acceptance, human mathematical
review, or exhaustive publication-priority review.

## Reproduce

From this directory:

```sh
python checks/verify.py
python checks/verify_source.py
python checks/fibres.py checks/demo.json
python lean/scripts/sync_targets.py --check
```

The exact checks require Python and SymPy; the certificate program itself uses
only Python's standard library. It returns an alternative model, a certified
open interval, the exact joint distribution, and a zero residual. For a separated
root it reports that no exceptional-fibre certificate applies; it does not claim
to implement parameter recovery.

For later compiler and kernel replay, **not executed in this work**:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/StrandFibres/comparator.json
```

Lean is pinned to `v4.37.0-rc1`; the manifest pins Mathlib commit
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The comparator permits only the
standard axioms `propext`, `Quot.sound`, and `Classical.choice`; this is its policy,
not an executed axiom-audit result. A Palomar submission uses
`kaehler2017.1-strand-symmetric-fibres/lean` as the project path.

## Limits and next steps

The proved source statements concern strictly positive discrete-time matrices.
They do not settle boundary or singular models, continuous-time embeddability,
the dimension or full global structure of fibres, or general rooted-topology
recovery. The arbitrary descendant-channel contraction is formalized exactly;
its interpretation as an entire rooted Markov tree uses the usual conditional
independence factorization, which is not separately represented as a graph-level
Lean construction. Kaehler's already published sufficiency direction is credited
context, outside the new Lean library.

A source/literature search on 29 November 2026 found the original sufficiency
result and subsequent work on other strand-symmetric questions, but no primary
source resolving this precise all-exceptional-interior obstruction. That search
is not an exhaustive originality certification.

The-Anh Vu-Le directed the work. OpenAI Codex agents produced and reviewed the
research draft, Lean source, and reference checks. Apache-2.0; see the repository
[license](../LICENSE).
