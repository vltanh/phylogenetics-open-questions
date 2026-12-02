# Four-species reticulation with heterogeneous branch probabilities

This draft answers a restricted form of `cavender1981.1`. When the competing explanations are a common quartet tree with arbitrary character-specific symmetric binary branch probabilities and a positive four-cycle with independent parent choice by site, some four-cycles can be detected with controlled error. Other positive four-cycles have exactly the same distribution of every finite alignment as a mixture on one resolved tree. Both kinds occupy nonempty open regions of the cycle parameter space.

The test uses the six pair sign moments and the fourth sign moment from Cavender's eight pattern counts. On a true split $ij\mid kl$, the fourth moment is bounded by each same-side pair moment. These inequalities survive separate branch parameters for every character and arbitrary finite mixtures on the same topology. The test rejects only when all three splits violate at least one bound beyond the finite-sample error allowance.

[Manuscript PDF](docs/paper.pdf) · [TeX](docs/paper.tex) · [Original question, pp. 219–223](https://doi.org/10.1016/0025-5564(81)90087-0)

## Scope and prior work

For independent sites the test has level at most $\alpha$ against the full fixed-topology symmetric null and has power at least $1-\alpha$ above the sample bound in Theorem 2. Rejection supports a four-cycle when the two stated classes exhaust the candidates. Asymmetric character dynamics, dependent sites, and a species tree with multiple gene-tree topologies are outside these claims. The exact overlap also shows that increasing sample size cannot resolve some histories even within the two specified classes.

Gross and Long's Proposition 4.7 treats generic separation from homogeneous CFN tree laws. Matsen, Mossel and Steel's Corollary 17 and Proposition 22 give the fixed-topology mixture background. The existing catalogue draft for `frohn2026.1` gives tests against homogeneous tree or restricted triangle models and different overlap examples. Its earlier result and the original Cavender examples remain separate from this larger null and the explicit positive-cycle versus heterogeneous-tree witness. [Gross and Long](https://doi.org/10.1137/17M1134238) · [Matsen, Mossel and Steel](https://doi.org/10.1007/s11538-007-9293-y) · [Earlier draft, PR #286](https://github.com/vltanh/phylogenetics-open-questions/pull/286)

Repository and all-state PR searches used the stable ID, the original hybridization phrasing, CFN, and sunlet. No previous PR was dedicated to this stable ID. The closest overlapping package was PR #286. The 2026 sequence-length paper motivates the same four-cycle model, but its empirical log-distance analysis is unnecessary here. [Frohn et al.](https://doi.org/10.1007/s00026-026-00830-0)

## Verification

Run the exact finite check from this directory.

```sh
python checks/verify.py
```

The check constructs both displayed trees from binary transition kernels, computes the sixteen pattern probabilities, and reproduces the detection margin, the full 16-cell law equality, and the determinant for the open overlap. The manuscript gives the general proofs.

The [Lean project](lean/) is a source draft with 13 unfinished proof bodies in its library. The matching Challenge has 13 intentional placeholders and the Solution points to the library statements. The missing arguments include the finite kernel identities, the concentration proof, and the continuity steps. Lean compilation and Palomar checks are deferred. The [standalone source archive](palomar-source.zip) contains the pinned project and its licence. [Archive checksum](palomar-source.sha256)

## Credits

James A. Cavender posed the question. The-Anh Vu-Le directed the catalogue work. OpenAI Codex found the test and witnesses, wrote the manuscript, drafted the Lean statements, and performed the finite checks.
