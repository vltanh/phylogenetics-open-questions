# Calibrated weighted induced length with missing taxa

This package addresses [liu2023-weighted.5](../../../questions/liu2023-weighted.5.json). It combines a locus-wise induced score with conditional-mean normalization of branch supports. A separate factor corrects topology-dependent coverage when observation propensities are supplied. For exact MSC gene trees, the population optimum is unique exactly when the targeted coverage determines the true topology.

- [Draft paper](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Published sources and repository audit](docs/SOURCES.md)
- [Reference scorer](scorer.py) and [exact checks](checks/verify.py)
- [Lean source](lean/CalibratedInduced/Main.lean) and [Palomar metadata](lean/palomar/CalibratedInduced/formalization.yaml)

The scorer accepts candidate trees as adjacency lists and loci as observed leaf sets plus calibrated factors and internal split marks. Use **minimize(candidates, loci)** to obtain all tied optimum IDs and their exact score. A locus-independent default mask scaling is **reference_mass = propensity = 1**, which cancels the mask factor in the independent-deletion version. See the small exact examples in the checker. The scorer uses a supplied candidate set and supplied calibration values. Comparative empirical accuracy and calibration from typical estimated gene trees remain open.

The standalone source project is under **lean/** and uses pinned dependency revisions. The seven draft theorem proofs are currently unfinished. Challenge and Solution have corresponding declarations. The finite Lean model exposes the marked population ratio, split-deficit inequality, coverage gap, sampling bound, and quartet obstructions. The proof of the cyclic-order argument for a binary tree and the expected MSC distance representation are in the manuscript. Lean compilation, kernel verification and Comparator replay were deferred.

Liu and Warnow posed the question. Morel, Williams and Stamatakis developed the unweighted score. The-Anh Vu-Le directed the project work. OpenAI Codex developed the calibrated criterion, examples, and draft package.
