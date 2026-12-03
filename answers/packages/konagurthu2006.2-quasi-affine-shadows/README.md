# Exact incremental alignment with quasi-affine gap penalties

This draft addresses [konagurthu2006.2](../../../questions/konagurthu2006.2.json).
The algorithm retains state changes caused by projected double gaps
and joins forward and backward costs by their common incoming
column mask. Its incremental shadows preserve all globally optimal
alignments and all optima of the intermediate row subsets. The
weighted transition transform takes $O(k3^k)$ operations per dense
coordinate on $k$ rows.

[Draft PDF](docs/paper.pdf) · [TeX](docs/paper.tex) · [Prior work](docs/SOURCES.md) · [Credits](docs/CREDITS.md)

Run `python3 checks/verify.py` for the independent finite-path
verification. The Python prototype uses synthetic input and includes
one optimal traceback. Natural affine gaps, divide-and-conquer
integration and comparative runtime on large biological data are
outside the result.

The [standalone Palomar archive](submission/konagurthu2006.2-quasi-affine-shadows-palomar.zip)
includes pinned Lean and Mathlib, eight unfinished proof targets,
and the manuscript and executable checks. Lean and Comparator
compilation are deferred.
