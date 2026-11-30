# Unknown composition from second count moments

**Question:** `xue2026.4` — identify the unknown binary reset probability, ancestral one-mer count and scaled substitution rate in the model of Xue, Legried and Fan.

**Draft result:** first and second count moments suffice, with a complete description of the sole exceptional family. The proof extends to every finite alphabet with reset substitutions and single-site indels, including equal insertion and deletion rates.

## Result and scope

Let `M > 0` be the known ancestral length, `beta = exp((lambda-mu)t)`, `c = lambda (beta-1)/(lambda-mu) > 0` (or `lambda t` when the rates agree), `h = beta-c`, and `d = exp(-(mu+nu)t)`. There is no immortal link. For count `C_i` and total length `N`, put

```
u_i = E[C_i]
K_Ni = Cov(N,C_i) - E[C_i]
K_ii = Var(C_i) - E[C_i]
K_NN = Var(N) - E[N]
```

The unknown reset probability is

`pi_i = (K_Ni + h u_i)/(M beta c)`.

For an interior coordinate, let `Delta = u_i-M beta pi_i`, `A=M pi_i(1-pi_i)`, `B=(1-2pi_i)Delta`, and `S=-K_ii+2pi_i K_Ni-pi_i^2 K_NN`. The unique positive root of `A d^2+B d=S` gives `d`; then every ancestral count is `m_i=M pi_i+(u_i-M beta pi_i)/d`, and `nu t=-log(d)-mu t`.

The only unidentifiable substitution rate occurs when the reset distribution is concentrated on one symbol and every ancestral symbol is that same symbol. This includes a one-symbol alphabet. Boundary coordinates, zero reset probabilities, a critical birth–death process, and zero substitution rate are covered explicitly. The binary source uses `a=count(1)` and asks for `pi_0`; here `p=pi_1` and `pi_0=1-p`.

Only `O(q)` summaries and arithmetic operations are needed for an alphabet of size `q`, plus one square root. The reference inverse is designed for exact population moments; it is not a constrained fit to noisy empirical moments. First moments alone are insufficient even with positive insertion. Zero insertion admits full-law collisions, and the empty ancestor has no information.

This is distributional identifiability conditional on the known length and indel quantities in the original question. It is not a result on one increasingly long sequence, long indels, arbitrary substitution matrices, or recovering ancestral symbol order from one-mer counts.

## Files

- `docs/paper.pdf` and `docs/paper.tex`: five-page draft with the complete inverse and fibre proofs.
- `lean/TkfComposition/`: concrete PGF factors, second jets, inverse and fibre proofs.
- `lean/palomar/TkfComposition/`: independent Challenge, matching Solution, Comparator configuration and v0.4 metadata.
- `COVERAGE.md`: result-by-result statement/proof correspondence and the probability background boundary.
- `checks/recover.py`: reference exact-moment inverse; `checks/example.json` is a three-symbol example.
- `checks/verify.py`: symbolic PGF differentiation, exact inverse and boundary checks.
- `checks/independent_generator.py`: independent computation from the original count-process generator.
- `RESEARCH.md` and `VERIFICATION.md`: source, novelty and review records.

## Reproduce the checks

```sh
python checks/verify.py
python checks/independent_generator.py
python checks/recover.py checks/example.json
python checks/source_check.py
python checks/package.py --check
```

The example recovers reset probabilities `(1/5,3/10,1/2)`, root counts `(1,3,1)`, and attenuation `1/8`. `checks/requirements.txt` lists the optional Python dependencies for symbolic, numerical-generator and schema checks; the inverse itself uses only the standard library.

To rebuild the paper:

```sh
cd docs
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
```

## Lean and Palomar handoff

**The Lean proof is a source-reviewed, uncompiled draft.** Its 29 submission targets have exactly matching statements and independent definitions. No proof holes or new axioms occur in the proof library or Solution. The Challenge's 29 deliberate placeholders are specifications, not missing Solution proofs. Lean elaboration, kernel replay, dependency audit and Comparator/NanoDa validation have not been run.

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

Xue, Legried and Fan, *Joint Identifiability of Ancestral Sequence, Phylogeny, and Mutation Rates Under an Indel Model*, Journal of Computational Biology (2026), [DOI 10.1177/15578666261504447](https://doi.org/10.1177/15578666261504447); [author manuscript](https://arxiv.org/html/2410.09620v2), especially Definition 1, Proposition 2, Section 4.2 and Appendix 7.2.1.

The-Anh Vu-Le directed the work. OpenAI Codex agents derived the inverse, drafted the manuscript and Lean development, and independently checked the original generator. No human peer review, source-author endorsement or exhaustive publication-priority claim is made. License: Apache-2.0; see `LICENSE`.

## Concrete definition protection

`lean/palomar/TkfComposition/definitions.json` records every explicit canonical
definition, the `Jet` structure and its constructor/projections, and the SHA-256
of the copied source. The generator and source checker enforce this inventory.
The comparator's `definition_names` list is intentionally empty: that option
identifies definitions whose bodies are left unspecified, not ordinary model
definitions. Concrete dependencies are compared transitively through the target
theorems. See the [official Lake documentation](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/).
