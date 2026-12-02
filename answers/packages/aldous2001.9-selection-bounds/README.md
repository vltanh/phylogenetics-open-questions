# Conditional speciation-rate contrasts from sister-clade imbalance

For prespecified, independent sister-clade pairs with complete sampling, conditioned on both founders surviving and each pair's total richness, this package bounds the largest speciation-rate ratio. It assumes sister clades have a common fixed age within each pair, constant clade-specific speciation rates, and the same constant extinction rate within each pair. Ages and extinction rates may differ between pairs. The bound uses only unordered daughter counts.

- [Draft paper](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Original question, related literature and scope](docs/sources.md)
- [Reference calculation and mathematical replay](checks/verify.py) and [results](checks/results.json)
- [Pinned Lean definitions](lean/SelectionBounds/Core.lean) and [standalone Palomar source archive](palomar-source.zip)

Run `python3 checks/verify.py 1:59 2:58 --ratio 23/20` to compute the conditional worst-case tail at the supplied ratio and a rational bracket for the 95% lower endpoint. Run `python3 checks/verify.py --verify` to replay the checks. The arithmetic for the finite laws and confidence inversion uses Python fractions. The constant-rate grid check uses 65-digit decimal arithmetic.

The manuscript proves stochastic ordering, sharp identification of the compatible rate-ratio set from the conditional law, and finite-sample coverage of the lower endpoint. It constructs a locally critical model with the same conditional unranked shape distribution. It also shows that time variation in shared extinction can invalidate the speciation-rate bound. Selection as a causal interpretation requires evidence that an inherited trait produces the rates.

The Lean draft states fifteen analytic and finite-law conclusions using the manuscript's formulas. All fifteen proofs remain unfinished in `Solution.lean`. The stochastic derivation of the one-founder law, the common reconstructed shape kernel and the thinning law are documented in the paper. Lean and Comparator compilation were deferred.

David J. Aldous posed the question. Nee, May and Harvey provide the birth–death and reconstructed process formulas, and the cited work by Slowinski and Guyer, McConway and Sims, Paradis and Verboom and coauthors supplies the comparative background. The repository contributors prepared this draft with OpenAI Codex (GPT-6) assistance under The-Anh Vu-Le's direction. A separate Codex review checked the mathematical argument.
