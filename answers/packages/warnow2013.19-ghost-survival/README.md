# Detecting an unsampled basal donor from pairwise coalescence times

Partial answer to [warnow2013.19](../../../questions/warnow2013.19.json). The [draft paper](docs/paper.pdf) and [TeX source](docs/paper.tex) give the model and proofs.

Under a pure multispecies coalescent all pairwise survival curves become proportional after the species root, even if ancestral population sizes vary over time. A single pulse from a donor older than the sampled root breaks that proportionality. With at least three species, the exact marginal curves also identify the recipient, inheritance probability, and donor divergence time. A two-species example gives the exact sampling boundary for this model. The pulse time itself cannot be recovered with one gene lineage per sampled species.

The finite-locus test allows bounded dating error and a specified number of inaccurate dates per pair, with explicit error bounds. Run `python checks/verify.py` for independent rational identities and seeded three-species coalescent checks. Its `calibrated_test` function accepts a mapping from each unordered pair of sampled taxa to its dates by locus, a false-positive tolerance `alpha`, and optional `error_bound`, `hazard_cap` and per-pair `outliers`. The result returns the maximum determinant and its witnessing times and pairs. The probability that the supplied error bounds fail must be added to `alpha`.

The scope is one unsampled basal donor versus a panmictic species tree. Duplication and loss, multiple pulses, ancestral structure, and estimating or calibrating dates directly from finite alignments remain open here.

The standalone `palomar-source.zip` pins `leanprover/lean4:v4.37.0-rc1` and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Nine theorem bodies remain unfinished. The paper supplies the coalescent, observational-equivalence and finite probability arguments, and the Lean draft states the marginal identities and deterministic calibration bounds. Lean and Comparator compilation were deferred.

Tandy Warnow posed the question. The-Anh Vu-Le directed the work. OpenAI Codex assisted with the mathematical drafting, checks and formalization sources.
