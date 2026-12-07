# Minimum level with one rooted triplet per triple

The variable-cap positive-fit problem is NP-complete even when exactly one rooted resolution is specified on each triple. A deterministic expansion preserves both optimal level and optimal total reticulation count. Random singly resolved tables have minimum level at least \(n-\lceil4\log_3 n+5\rceil\) with probability tending to one. A singly resolved table is an exact network profile precisely when it is a tree profile, which can be recognized in cubic time. [Manuscript](docs/paper.pdf)

Lean verifies dense SN-set laminarity, uniqueness of a complete singly resolved subprofile, the corresponding consequence for exact reflection, and the side-count and copy-quota bounds. The manuscript proves the network reduction, approximation consequences, limit theorem, and recognition algorithm. [Proof scope](docs/REPORT.md) · [Source archive](palomar-source.zip)

Run `python checks/check_encoding.py` and `python checks/verify.py` for exact finite checks. The lower-bound calculator `python checks/certificate.py input.txt -t 2` takes integer triples with the outgroup last. Its optional `--subset-dp` computes the exponential deletion-order lower bound.
