# Finite-sample evidence for the binary LCS four-fifths conjecture

This draft makes partial progress on [chvatal1975.1](../../../questions/chvatal1975.1.json). Section 5 asks whether the limiting expected longest common subsequence length per bit of two independent fair binary words exceeds \(4/5\). [Chvátal and Sankoff, p. 315](https://doi.org/10.2307/3212444)

The test bounds the upper tail of the sample's optimal LCS score using bounded differences over individual bits. The same bound applies to any scores known to lie below the corresponding optima. The fixed experiment scored 256 pairs of 8192-bit words and observed \(424835/524288=0.8103084564\ldots\). Under the independent fair-bit model, subtracting \(1/250\) gives a lower confidence endpoint \(52842231/65536000=0.8063084564\ldots\) with false-exceedance probability at most \(\exp(-33.554432)\). The deterministic threshold remains open. The operating-system random source supplies the captured bytes, and independence and fairness are the statistical assumptions for the experiment.

- [Draft paper (PDF)](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Fixed sample plan](checks/sample-plan.json), [capture](checks/sample.bin), [score replay](checks/replay.py), and [recorded scores](checks/sample-results.json). Run `python3 checks/replay.py` in the package. The byte checksum is in the score record.
- [Scalar replay](checks/scalar-replay.cpp) independently agrees on all 256 scores. Compile it as C++17 and pass the path of `checks/sample.bin` as its sole argument. Its output is the per-pair score, one per line, in sample order.
- [Lean definitions](lean/LCSThreshold/Defs.lean) and [seven draft statements](lean/LCSThreshold/Main.lean). The bodies are explicitly unfinished. Lean and Comparator checks were deferred. The random-source model and sampled arithmetic are documented in the paper and replay.
- [Standalone Palomar source archive](palomar-source.zip) and [SHA-256](palomar-source.zip.sha256). The `lean/` directory is a Lake project with Lean `v4.37.0-rc1` and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

The-Anh Vu-Le directed the research. OpenAI Codex developed the test in this setting, ran the experiment and replays, and prepared the paper and Lean targets. Chvátal and Sankoff posed the question, McDiarmid supplies the concentration inequality, and Allison and Dix developed the bit-string algorithm.
