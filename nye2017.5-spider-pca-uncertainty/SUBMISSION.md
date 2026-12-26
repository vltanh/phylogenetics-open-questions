# Palomar submission handoff

Status: **Partial research result; uncompiled formalization draft**. No external submission has occurred.

- Project: `nye2017.5-spider-pca-uncertainty/lean`
- Challenge: `SpiderPCA.Challenge`
- Solution: `SpiderPCA.Solution`
- Comparator: `lean/palomar/SpiderPCA/comparator.json`
- Metadata: `lean/palomar/SpiderPCA/formalization.yaml`
- Paper: `docs/paper.pdf`, source `docs/paper.tex` and included `docs/full_geometry.tex`
- Bundle: `submission.zip`, checked by `ARCHIVE_SHA256` and its included `SHA256SUMS`

There are 39 independent targets. The permitted axiom list is `propext`, `Quot.sound`, and `Classical.choice`. No custom axioms or solution admissions are present in the source, but this is not an executed dependency audit. Run the documented Lean build, axiom audit and sandboxed Comparator/NanoDa gate before treating the package as formally verified or accepted. Human mathematical and novelty review remain outstanding.

The main positive result is finite-sample simultaneous coverage for bounded full-BHV principal loci, with a derived 3R vertex cap for canonical unrestricted PC1 and explicit numerical certification. Generic risk inversion and CAT(0) ingredients are credited. The formal interfaces and the unmechanized BHV/net bridges are detailed in the manuscript. The zero-coverage supporting result concerns endpoint bands contained in the observed ray envelope, including ordinary percentile bands, and does not refute every resampling method.
