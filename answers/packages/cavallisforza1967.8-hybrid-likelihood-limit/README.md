# The Cavalli-Sforza–Edwards hybrid iteration converges to the wrong point

**Claimed counterexample.** On three contemporaneous tips and two quantitative characters, every positive initialization of the authors’ hybrid algorithm converges geometrically to a point with nonzero likelihood gradient. The same data have a strict interior likelihood maximum. Starting the iteration at that maximum takes it away from the peak. All iterates stay away from zero-length branches. [The 1967 question, pp. 560–562](https://doi.org/10.1111/j.1558-5646.1967.tb03411.x) · [Manuscript](docs/paper.pdf) · [LaTeX](docs/paper.tex)

Cavalli-Sforza and Edwards alternated a conditional spatial likelihood fit with an unweighted least-squares fit of squared spatial edge lengths to durations. At any positive fixed point with two characters, their root-age likelihood score is positive whenever the two root-child durations differ. This covers every fixed point of a resolved three-tip tree with contemporaneous tips. Equal-duration two-tip data give an exact positive case.

For the explicit example, take sister tips at (0, √7) and (0, −√7), with the outgroup at (11, 0). The ratio of root age to cherry age converges to 3 with error at most (4/5)ⁿ times its initial error. The limiting cherry and root ages are 52/5 and 156/5. The joint likelihood has a strict interior maximum at age ratio 3.76981934…, and the negative log likelihood’s derivative in the simultaneous log-age scaling direction at the hybrid limit is 7/13.

The replacement algorithm fits the same time block with inverse-square duration weights and checks the actual objective along the proposed time displacement. The manuscript proves its stationarity criterion and strict descent at a nonstationary point. Felsenstein’s later marginal likelihood instead integrates over the ancestral positions and answers a different estimation question. [Felsenstein 1973](https://pmc.ncbi.nlm.nih.gov/articles/PMC1762641/) · [Armijo’s descent rule](https://doi.org/10.2140/pjm.1966.16.1)

## Evidence and package status

Run `python3 checks/verify.py` from this directory. It independently solves the spatial and time normal equations at 105 exact rational initializations, checks the fixed point and its nonzero score, starts at the numerical likelihood maximum, and verifies descent of the weighted replacement. The manuscript contains the all-starts proof. [Executable algorithms](checks/hybrid.py) · [Independent checks](checks/verify.py)

All 22 original Challenge targets pass the pinned full build, target dependency audits and Comparator under both NanoDa and Lean's default kernel. The enforcing whole-library audit covers 108 library/Solution declarations and allows only the three standard logical dependencies. All original theorem statements and the 21 mathematical definitions are preserved. Only the independent Challenge has intentional placeholders. The complete counterexample remains **Claimed**; machine verification does not establish a published literature solution. [Definitions](lean/Hybrid/Defs.lean) · [Draft proofs](lean/Hybrid/Main.lean) · [Challenge](lean/palomar/Hybrid/Challenge.lean) · [Solution](lean/palomar/Hybrid/Solution.lean) · [Metadata](lean/palomar/Hybrid/formalization.yaml)

The companion docs and portable source archive include the Apache license, linked sources and theorem alignment. The repository project root is `drafts/cavallisforza1967.8-hybrid-likelihood-limit/lean`; Comparator and metadata paths within it are `palomar/Hybrid/comparator.json` and `palomar/Hybrid/formalization.yaml`. No external registry submission is claimed. [Credits](docs/CREDITS.md)


[Source/model and proof review](docs/AUDIT.md) ·
[Verification receipt](checks/kernel-verification.json) ·
[Portable archive](submission.zip) · [Checksum](submission.sha256).

To reproduce companion checks from this directory:

```sh
python3 checks/verify.py
pip install -r checks/requirements.txt
python3 checks/independent_verify.py
python3 checks/source_audit.py
python3 checks/package.py --check
cd lean
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/Hybrid/comparator.json
```

The independent symbolic checker derives both historical normal-equation blocks
and verifies 11 identities/score facts. Lean is pinned to `v4.37.0-rc1` and
Mathlib to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The source review explains
the explicit two-character specialization and why Felsenstein's ancestral
marginal likelihood does not answer this joint-iteration question.
