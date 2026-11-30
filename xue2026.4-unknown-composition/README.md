# Joint recovery from low-order count moments

**Question:** `xue2026.4` — identify the unknown binary reset probability, ancestral one-mer count and scaled substitution rate in the model of Xue, Legried and Fan.

**Draft result:** ancestral length, scaled insertion/deletion/substitution rates, reset composition and the ancestral count vector are jointly identifiable without known mutation inputs. Three length cumulants and first/second count summaries give an explicit inverse, with complete empty-root and silent-root fibres. The result covers every finite alphabet, equal insertion/deletion rates, zero deletion and zero substitution. The original conditional second-moment inverse is retained as the key step.

## Result and scope

After recovering the indel inputs as below, let `M > 0` be the ancestral length, `beta = exp((lambda-mu)t)`, `c = lambda (beta-1)/(lambda-mu) > 0` (or `lambda t` when the rates agree), `h = beta-c`, and `d = exp(-(mu+nu)t)`. There is no immortal link. For count `C_i` and total length `N`, put

```
u_i = E[C_i]
K_Ni = Cov(N,C_i) - E[C_i]
K_ii = Var(C_i) - E[C_i]
K_NN = Var(N) - E[N]
```

No ancestral length or indel rate needs to be supplied. Put `ell=E[N]`, `K2=Var(N)-ell`, and `K3=E[N(N-1)(N-2)]-3E[N(N-1)]ell+2ell^3`. Then

```text
beta = sqrt(2 K3/ell - 3 (K2/ell)^2)
c = (beta + K2/ell)/2
M = ell/beta
lambda*t = c log(beta)/(beta-1)     if beta != 1
lambda*t = c                       if beta == 1
mu*t = lambda*t - log(beta)
```

The positive square root is unique. This regular-coordinate length inverse is a credited reformulation of Xue–Legried–Fan's existing three-length-moment result, extended through criticality. Its role here is to remove the known inputs from the new composition theorem. The actual cubic family-jet product is proved before the inverse; no desired moment identity is assumed.

The unknown reset probability is

`pi_i = (K_Ni + h u_i)/(M beta c)`.

For an interior coordinate, let `Delta = u_i-M beta pi_i`, `A=M pi_i(1-pi_i)`, `B=(1-2pi_i)Delta`, and `S=-K_ii+2pi_i K_Ni-pi_i^2 K_NN`. The unique positive root of `A d^2+B d=S` gives `d`; then every ancestral count is `m_i=M pi_i+(u_i-M beta pi_i)/d`, and `nu t=-log(d)-mu t`.

The only unidentifiable substitution rate occurs when the reset distribution is concentrated on one symbol and every ancestral symbol is that same symbol. This includes a one-symbol alphabet. Boundary coordinates, zero reset probabilities, a critical birth–death process, and zero substitution rate are covered explicitly. The binary source uses `a=count(1)` and asks for `pi_0`; here `p=pi_1` and `pi_0=1-p`.

Only `O(q)` summaries and arithmetic operations are needed for an alphabet of size `q`, plus two square roots and logarithms for the full joint inverse. The reference inverse is designed for exact population moments; it is not a constrained fit to noisy empirical moments. First moments alone are insufficient even with positive insertion. Zero insertion admits full-law collisions, and the empty ancestor has no information.

This is joint distributional/population-moment identifiability. Absolute time and rates remain confounded; only their products are identified. Empty ancestors form one all-parameter fibre, and a nonempty ancestor cannot be confused with an empty one. It is not a result on one increasingly long sequence, long indels, arbitrary substitution matrices, or recovering ancestral symbol order from one-mer counts.

## Zero insertion and the full-sequence consequence

At zero insertion, the boundary admits a stronger classification than a single collision example. With a mixed ancestor, third count cumulants recover attenuation and ancestral counts; composition is recovered whenever substitution is positive. If substitution is zero, composition is unused and invisible. The package proves complete scalar/binary fibres, including monochromatic endpoints, and an alphabet corollary explicitly comparing nonmonochromatic ancestors on both sides. The actual count cubic jet and full-PGF identities are included. `checks/no_insertion_verify.py` independently constructs and compares complete finite joint count laws. The joint CLI remains scoped to positive insertion; the boundary inverse is supplied mathematically and checked separately.

On the authors' original binary domain with strictly positive rates, full-support composition and unequal insertion/deletion rates, the **full sequence law** also identifies the ordered ancestor without known composition: our count inverse identifies the inputs, then [Xue–Legried–Fan Theorem 4](https://arxiv.org/html/2410.09620v2) supplies their published ordered reconstruction. This does not recover order from counts, and the published reconstruction is outside the finite-jet Lean target coverage. No new order-recovery claim at criticality or zero deletion is made.

## Files

- `docs/paper.pdf` and `docs/paper.tex`: draft with the complete conditional and joint inverse/fibre proofs.
- `lean/TkfComposition/`: concrete PGF factors, second and cubic jets, joint inverse and all-root fibre proofs.
- `lean/palomar/TkfComposition/`: independent Challenge, matching Solution, Comparator configuration and v0.4 metadata.
- `COVERAGE.md`: result-by-result statement/proof correspondence and the probability background boundary.
- `checks/recover.py`: conditional exact-moment inverse; `checks/example.json` is a three-symbol example.
- `checks/recover_joint.py`: full joint inverse with exact positive-integer length and ancestral-count checks; `checks/joint_example.json` requires no known mutation parameters.
- `checks/joint_verify.py`: independent cubic-generator recovery, joint inverses and exact invalid-input tests.
- `checks/verify.py`: symbolic PGF differentiation, exact inverse and boundary checks.
- `checks/independent_generator.py`: independent computation from the original count-process generator.
- `RESEARCH.md` and `VERIFICATION.md`: source, novelty and review records.

## Reproduce the checks

```sh
python checks/verify.py
python checks/independent_generator.py
python checks/recover.py checks/example.json
python checks/joint_verify.py
python checks/no_insertion_verify.py
python checks/recover_joint.py checks/joint_example.json
python checks/source_check.py
python checks/package.py --check
```

The conditional example recovers reset probabilities `(1/5,3/10,1/2)`, root counts `(1,3,1)`, and attenuation `1/8`. `checks/requirements.txt` lists the optional Python dependencies for symbolic, numerical-generator and schema checks; the inverse itself uses only the standard library.

The joint example recovers `M=5`, `beta=1`, `c=1/3`, both scaled indel rates `1/3`, composition `(1/3,2/3)`, ancestral counts `(1,4)`, and `d=1/10`. It covers the critical case. The joint inverse validates rational/algebraic identities and integer counts exactly, including values closer to an integer than decimal working precision; logarithmic rate values are high-precision approximations.

To rebuild the paper:

```sh
cd docs
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
```

## Lean and Palomar handoff

**The Lean proof is a source-reviewed, uncompiled draft.** Its 64 submission targets have exactly matching statements and independent definitions. No proof holes or new axioms occur in the proof library or Solution. The Challenge's deliberate placeholders are specifications, not missing Solution proofs. Lean elaboration, kernel replay, dependency audit and Comparator/NanoDa validation have not been run.

After installing the pinned Lean/Mathlib dependencies, run:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python scripts/generate_submission.py --check
lake env lake comparator --config=palomar/TkfComposition/comparator.json
```

Submission coordinates:

- Repository: `https://github.com/vltanh/phylogenetics-open-questions`
- Project path: `xue2026.4-unknown-composition/lean`
- Comparator: `palomar/TkfComposition/comparator.json`
- Metadata: `palomar/TkfComposition/formalization.yaml`
- Standalone archive: `submission.zip`; hashes: `MANIFEST.sha256` and `submission.sha256`.

Use the immutable commit of the question's PR when submitting. The package is prepared for Palomar review; it has not been registered or accepted.

## Source and credit

Xue, Legried and Fan, *Joint Identifiability of Ancestral Sequence, Phylogeny, and Mutation Rates Under an Indel Model*, Journal of Computational Biology (2026), [DOI 10.1177/15578666261504447](https://doi.org/10.1177/15578666261504447); [author manuscript](https://arxiv.org/html/2410.09620v2), especially Definition 1, Theorem 2, Propositions 1–2, Sections 4.1–4.2 and Appendix 7.2.1. Three-length-moment identification is credited prior work. The earlier [critical TKF length draft, PR #42](https://github.com/vltanh/phylogenetics-open-questions/pull/42), addresses a related birth–death–immigration model and is not duplicated as a new question here.

The-Anh Vu-Le directed the work. OpenAI Codex agents derived the inverse, drafted the manuscript and Lean development, and independently checked the original generator. No human peer review, source-author endorsement or exhaustive publication-priority claim is made. License: Apache-2.0; see `LICENSE`.

## Concrete definition protection

`lean/palomar/TkfComposition/definitions.json` records every explicit canonical
definition, the `Jet` and `LengthJet` structures and their constructors/projections, and the SHA-256
of the copied source. The generator and source checker enforce this inventory.
The comparator's `definition_names` list is intentionally empty: that option
identifies definitions whose bodies are left unspecified, not ordinary model
definitions. Concrete dependencies are compared transitively through the target
theorems. See the [official Lake documentation](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/).
