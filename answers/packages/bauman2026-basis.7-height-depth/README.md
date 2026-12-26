# Exact Yule moments for height and leaf-depth statistics

Height-number counts represent \(B_1\) and maximum depth. Leaf-depth counts represent \(B_2\) and Sackin’s index. A quadratic depth lift represents depth variance. Affine functions of the raw depth counts fail to represent variance or height from six leaves onward. The profile coincidences show which statistics the individual bases cannot distinguish. [Question](../../../questions/bauman2026-basis.7.json) · [Manuscript](docs/paper.pdf)

With Python 3.10 or later, run `python -B code/run.py 6` for the exact height law and joint means and covariances of \(B_1\), \(B_2\), height, Sackin’s index and depth variance. `basis_coordinates` gives joint means and covariances for height and depth coordinates. A requested depth uses the counts through that depth. The arithmetic and storage bounds hold for fixed internal dimension and moment order.

Lean verifies the coordinate identities, affine obstructions, profile witnesses and height-conditioned root split. The [source archive](palomar-source.zip) contains the manuscript, reference, checks and pinned Lean package. [Checksum](palomar-source.sha256) · [Verification instructions](VERIFICATION.md) · [Research note](RESEARCH_NOTE.md)
