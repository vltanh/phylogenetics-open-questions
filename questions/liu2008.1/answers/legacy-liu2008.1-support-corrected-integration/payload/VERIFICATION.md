# Verification record

## Completed

- Read the original 2008 source at pp. 2082–2083 and the later BEST 2.0 note. The latter explicitly distinguishes its joint algorithm from versions 1.6 and 1.7.
- Reviewed the mathematical arguments and the manuscript-to-declaration correspondence. The no-data calculation was independently rederived by another research agent.
- Reviewed relevant Mathlib signatures at the pinned revision, including real and interval integrals, integer-power integrals, finite geometric sums, and harmonic-sum divergence.
- Generated the standalone Challenge and Solution directly from the library definitions and theorem blocks. The generator's `--check` mode verifies exact source agreement, including all 34 theorem statements.
- Checked that the library and standalone Solution contain no `sorry`, `admit`, new `axiom`, or `native_decide` declarations. The Challenge intentionally uses `sorry` to specify each target.
- Ran `checks/verify.py`. It passed 400 exact finite-support calculations, 120 exact fixed/adaptively realizable constant traces, 15 genuine exponential-coalescent examples, 28 continuous-kernel integrals, 600 exact rational polynomial-CDF cases, and 24 direct integrations of the transformed joint density. Results are in `checks/results.json`.
- Rendered the six-page manuscript in two LaTeX passes, checked for unresolved references and overfull boxes, and visually reviewed every page.
- Validated metadata against the published v0.4 schema and checked the submission ZIP and SHA-256 manifests; the integration report records the schema digest and unrun formal-validation gates.

## Not performed

Lean elaboration, Lean-kernel proof checking, the axiom audit executable, Comparator, and NanoDa were not run. This is a source-reviewed proof draft, not a compiled or kernel-verified formalization. Their configurations and audit source are included for later validation. No Palomar submission was transmitted.

## Exact scope

The real-integral support identity, algebraic odds characterization, deterministic coalescent likelihood calculations, continuous interval calculation, polynomial-density normalization, CDF bound and limit are represented by explicit Lean proof drafts. No key identity or limit is merely inserted as a hypothesis.

The paper supplies the elementary change of variables from exponential waiting times to the explicit joint density and the event inclusion translating the CDF limit into divergence-age collapse. These probability interpretations are not a formal construction of the complete stochastic model. Likewise, the optional-stopping consequence uses a deterministic identity proved for every positive integer count, and the posterior concentration on one atom; no general optional-stopping theorem is invoked. The ordinary ergodic law appears only as background, outside the numbered analytic targets.

General harmonic-mean identities are established prior theory. The proposed novel application and quantitative coalescent consequence remain subject to further literature and expert review. The result is a partial obstruction/correction for `liu2008.1`; the optimal adaptive-sampling question remains open in its full scope.
