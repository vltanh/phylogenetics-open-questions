# Rejection-free profile realignment under PIP

At a fixed insertion rate, the width-indexed recursion samples the exact alignment conditional. With an integer-shape Gamma rate prior, integrating the rate leaves a binomial width factor, and the table uses one coefficient per unit of shape. With an exponential prior the two-profile table is two-dimensional. A conditional Gamma draw restores the rate after the alignment draw. The manuscript also gives the conditional weights for a local topology and alignment update. [Question](../../../questions/pip.1.json) · [Manuscript](docs/paper.pdf)

Run `python -B checks/verify.py` with Python 3.10 or later for the exact path probabilities, sampling tickets, integrated factors and candidate topology normalizers. The reference takes full-tree column weights from its caller. Lean verifies the Gamma integration and normalization, the marking identity and finite-fiber normalization and detailed balance.

The [source archive](submission.zip) includes the manuscript, reference, checks and pinned Lean project. [Checksum](submission.zip.sha256) · [Verification instructions](SUBMISSION.md) · [Source notes](docs/RESEARCH.md)
