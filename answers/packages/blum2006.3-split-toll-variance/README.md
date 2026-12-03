# Identical variances and different limits for Yule split tolls

Blum, François and Janson ask in Remark 7 about varying split tolls and initially unknown variance scales. The draft computes the exact scale and constructs two tolls with identical finite-size variances. At the critical scale the normalized limiting laws have respective Gaussian variances one and one half. Above the critical scale one law collapses in probability, while the other has a nonzero contraction limit.

[Draft PDF](docs/paper.pdf) · [TeX](docs/paper.tex) · [Original question](https://doi.org/10.1214/105051606000000547)

Run `python checks/verify.py` to enumerate 2,056 weighted Yule trees, verify 72 exact moment and 84 cutoff identities, and check the third moment $9/4$ of the supercritical example at exponent one.

[Draft Lean declarations](lean/YuleSplitTolls/Main.lean) · [Standalone Palomar source archive](submission/palomar-submission.tar.gz)

Eight proofs are unfinished. Lean compilation and Comparator were deferred. The toolchain and Mathlib revision are pinned. OpenAI Codex wrote the proofs and drafts, directed by The-Anh Vu-Le. The manuscript credits the published variance transfer and contraction results.
