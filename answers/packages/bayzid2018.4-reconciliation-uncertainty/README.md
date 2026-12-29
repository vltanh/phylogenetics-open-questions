# Gene tree uncertainty in biological duplication and loss parsimony

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof map](docs/REPORT.md) · [Question](https://github.com/vltanh/phylogenetics-open-questions/blob/main/questions/bayzid2018.4.json)

Given noisy reports of gene clades, a conditional clade model yields posterior split probabilities. These determine expected duplications and losses under either biological loss convention and allow exact minimization of expected species tree cost. The paper gives a case where using the most probable gene tree instead raises expected cost by $21/46$.

The model assumes rooted binary trees and a fixed test panel with known sensitivity and false positive rates. Unobserved copies due to detection failure and empirical calibration are outside its scope.

## Reproduce the checks

From the catalogue package directory, use Python 3.10 or later with PyYAML, the pinned Lean toolchain and a Linux environment with Bubblewrap.

```sh
python3 -B checks/verify.py
python3 -B checks/noisy.py
python3 -B checks/package.py
sha256sum -c MANIFEST.sha256
(cd lean && lake exe cache get && lake build)
python3 -B checks/comparator.py
```

[Exact enumeration](checks/verify.py) compares path counts with the species decomposition, tests constrained optima and computes event distributions. [Noisy inference](checks/noisy.py) exposes `posterior` for clade and split probabilities and `estimate` for the minimum risk and a minimizing species tree. Use bit masks for sets, zero-based leaf indices, rational weights and sorted pairs of child masks for allowed splits. The functions support incomplete species coverage and repeated measurements.

The [Challenge](lean/palomar/ReconciliationUncertainty/Challenge.lean) imports definitions and states the targets with placeholders. The library and [Solution](lean/palomar/ReconciliationUncertainty/Solution.lean) have proofs. The [audit](lean/scripts/Audit.lean) allows only propositional extensionality, classical choice and quotient soundness. The [replay script](checks/comparator.py) compares fresh local exports with the Lean kernel, NanoDa and verified con-ron. It assumes trusted local sources and dependencies.

The [archive](submission.zip) puts the contents of `lean/` at the archive root. Verify its [checksum](submission.zip.sha256) before extraction. Run the package and manifest checks from the catalogue layout.

Md Shamsuzzoha Bayzid and Tandy Warnow posed the question. The-Anh Vu-Le directed this research. AI assistance covered the manuscript, formalization, implementation and review.
