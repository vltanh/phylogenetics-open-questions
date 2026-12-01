# Reticulation ambiguity and network balance

For the open direction in Fischer et al., Section 28.2, this package defines a conditional route entropy and computes it on any rooted finite acyclic network. Its maximum on binary level-1 networks with fixed leaf and reticulation counts has an exact greedy construction, also valid with a different alphabet for normal level-1 networks. Combining the entropy with longest-path Sackin depth yields a balance index under the published star/caterpillar criterion.

See [the manuscript](docs/paper.pdf), [source attribution](docs/CREDITS.md), and [verification](docs/REPORT.md). Run `python checks/ambiguity.py` for independent direct path and optimization checks.
