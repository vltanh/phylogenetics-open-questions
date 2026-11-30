# Exact GeoPIP segmentation marginalization

**Question:** `zhai2017.2` — sum over all segmentations, including arbitrarily many empty blocks, in the independent-category GeoPIP model of [Zhai and Bouchard-Côté (2017)](https://doi.org/10.1093/sysbio/syx033).

**Result:** an explicit finite likelihood algorithm for a **fixed supplied alignment**, completing the reduction suggested in the source paper. With `q = 1 − ρ`, mixture empty-block mass `e`, and `C = 1/(1 − qe)`, a positive segmentation with `k` blocks receives the exact multiplier

`ρ q^(k−1) C^(k+1)`.

There is no cutoff on empty-block counts. The recurrence costs `O(m n²)` arithmetic operations after the PIP single-column probabilities are supplied, where `m` is the number of categories and `n` the alignment length. It also computes exact posterior first moments. At `ρ = 1` it reduces directly to the one-block likelihood. Empty observations and zero-likelihood cases have separate correct handling.

The geometric-series method is classical and was proposed by the original authors. This contribution supplies the explicit formulas, a concrete raw-history bijection, a usable implementation, and a proof draft; it does not claim a new general elimination method or verified historical priority.

## Files

- [Paper](docs/paper.pdf), [LaTeX source](docs/paper.tex).
- [Lean definitions](lean/GeoPIPMarginal/Defs.lean), [concrete history coding](lean/GeoPIPMarginal/Coding.lean), [infinite-series proofs](lean/GeoPIPMarginal/Resummation.lean), [dynamic programming](lean/GeoPIPMarginal/DynamicProgramming.lean).
- [CLI and Python API](src/geopip_marginal.py), [PIP example input](src/example.json).
- [Independent enumeration checks](checks/verify.py), [recorded results](checks/results.json).
- [Proof coverage and validation](VERIFICATION.md), [source audit](SOURCE_AUDIT.md).
- [Palomar Challenge](lean/palomar/GeoPIPMarginal/Challenge.lean), [Solution](lean/palomar/GeoPIPMarginal/Solution.lean), [Comparator configuration](lean/palomar/GeoPIPMarginal/comparator.json), [metadata](lean/palomar/GeoPIPMarginal/formalization.yaml).
- [Submission instructions](SUBMISSION.md).

The portable [submission.zip](submission.zip) contains the manuscript and Lean project. Rebuild it with `python3 checks/package.py`.

## Status

This is a **reviewed research and Lean draft**. It contains complete proof scripts with no admitted proofs in the library or Solution; independent Challenge placeholders are intentional. **The Lean files have not been compiled, and no kernel audit or Comparator acceptance is claimed.** Static source checks and independent Python checks pass. Technical elaboration errors may remain.

The model boundary is explicit: PIP pruning supplies the block probabilities. The work sums independent category labels and segmentations of a given MSA. It does not estimate the MSA or tree, replace the published stochastic PIP construction, or establish statistical consistency. Optional boundary/segment posterior diagnostics in the Python table API are checked prototypes, not separate Lean targets.

## Run

```sh
python3 checks/verify.py
python3 src/geopip_marginal.py src/example.json
python3 lean/scripts/package_sources.py --check
```

The example produces log-likelihood `−8.524472965317475`, expected visible-block count `1.449767254990573`, and expected total latent-block count `1.669619085370333`.

The CLI accepts `mode: "pip"` with category weights, `nu`, empty-column probabilities, and per-column probabilities obtained from an upstream PIP pruning calculation. It uses log-space floating arithmetic. A `mode: "table"` input with `rho`, `empty`, and a square endpoint-indexed `blocks` matrix uses exact rational arithmetic; fractions may be written as strings such as `"1/3"`.

## Later machine verification

Lean and Mathlib are pinned to `v4.37.0-rc1`. These commands are supplied for later verification and were **not run** for this draft:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/GeoPIPMarginal/comparator.json
```

The complete question-level directory is the submission root; its Lean project path is `lean`. No external submission has been made.

## Credit and license

The-Anh Vu-Le directed the work; OpenAI Codex prepared this draft. The model and suggested marginalization route are due to Zhai and Bouchard-Côté; PIP probabilities are due to Bouchard-Côté and Jordan; general weighted epsilon elimination is credited to its existing literature. No human peer review is claimed. Apache-2.0; see [LICENSE](LICENSE).
