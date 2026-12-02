# Consistency of ASTRAL-Pro's rooting and tagging rule at small loss rates

This draft addresses catalogue question `astral-pro.2`. On a loss-free locus, every minimum-cost rooting under the published Algorithm 1 preserves the tags of persistent vertices and the tags of triple LCAs. In particular it admits the same speciation-driven quartets as the true rooted locus. For independent families under homogeneous duplication and loss, loss-free trees can be coupled to trees with loss. The draft gives an explicit positive-loss regime with statistical consistency of the per-locus quartet objective after inferred rooting and tagging.

[Manuscript PDF](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Lean draft status](LEAN.md) · [Standalone Palomar source](palomar-source.zip)

Run `python checks/verify.py` with Python 3.9 or later. It enumerates 8,094 equal-or-disjoint rooted trees drawn from up to four species with up to nine copy leaves, comparing 112,620 candidate rootings. It also checks 1,212,156 triple-LCA tags across alternative minimizing rootings and verifies the discordant loss example. The proof covers larger trees and the continuous-time model. The executable check covers the finite combinatorial examples.

The estimator takes exact unrooted binary gene trees, with no ILS or gene transfer. The restricted-search claim applies when the search retains the splits of any complete single-copy input tree. The sufficient bound is conservative. Consistency at arbitrary loss rates remains open.

The question and Algorithm 1 are by Chao Zhang, Celine Scornavacca, Erin K. Molloy and Siavash Mirarab. Lars Arvestad, Jens Lagergren and Bengt Sennblad supplied the birth–death model. The-Anh Vu-Le directed the work. OpenAI Codex developed and independently reviewed the argument and produced the code and draft Lean.
