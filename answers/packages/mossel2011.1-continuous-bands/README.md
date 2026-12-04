# Logarithmic phylogeny reconstruction with unknown continuous Potts branch scales

This draft addresses Steel's Program, stable ID mossel2011.1, for complete $b$-ary trees under a finite ferromagnetic Potts channel. Known consecutive bands of depths have independently unknown continuous scales. At each depth a known positive coefficient multiplies its band's scale. If ancestral reconstruction is possible at the largest allowed length, the topology and scale estimates can be recovered using $O(\log n+\log(1/\delta))$ sites with probability at least $1-\delta$ for a fixed number of bands.

For complete binary trees with a single unknown common edge length, the threshold for logarithmic topology recovery is the ancestral threshold away from equality, by combining the new upper bound with Mossel, Roch and Sly's polynomial lower bound. Arbitrary unbalanced shapes and unrestricted individual continuous lengths remain open in this package.

- [Manuscript PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Research notes and prior work](docs/RESEARCH.md)
- [Reference implementation](src/continuous_potts.py) and [checks](checks/verify.py)
- [Lean and Palomar draft](SUBMISSION.md), [archive](submission.zip), [checksum](submission.zip.sha256)

Elchanan Mossel, Sébastien Roch, and Allan Sly formulated the conjecture and proved the lower bound used here. OpenAI Codex assisted with the proof, source audit, implementation, checks and Lean statements under The-Anh Vu-Le's direction.
