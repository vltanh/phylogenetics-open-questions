# Verification

Run `python -B checks/verify.py` and compare with [results.json](checks/results.json).

The checker builds 1,104 arbitrary labeled core genealogies, including species overlap, and inflates pendant leaves. It compares 9,756 root costs and exact quartet equivalence-class maps at retained edges, including 5,568 minimum roots. All 4,416 internal expansion roots have higher cost. It checks 32 mixed moments against independent formulas for a single Yule stem or two independent Yule branches and eight weighted presence calculations against explicit geometric sums with controlled tails. The CLI reproduced a positive rational certificate for the long-terminal critical-rate example in the manuscript.

The TeX draft was compiled to PDF. Palomar schema, paired Challenge/Solution signatures, pinned revisions, deterministic archive checksum and extracted replay were checked. Lean and Comparator were deferred. Each of Challenge and Solution has seven proof placeholders. The Lean model reuses the tree, rooting and quartet definitions of the pinned #1189 source with attribution. It adds the pendant expansion graph conditions and an explicit abstract ancestral coupling interface. Realizing that interface from the continuous-time process, the finite PGF algorithms and corrected restricted search are covered by the manuscript arguments and executable checks.
