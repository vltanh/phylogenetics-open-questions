# Weighted and deep-coalescence objectives for optimal tree completion

This draft partially addresses [`octal.5`](../../../questions/octal.5.json). It gives exact completion under reference split penalties and total-length-normalized branch score, and computes the free-length BHV infimum with an attainment criterion. It also gives an exact (O(n\log n)) minimum deep-coalescence completion for fixed rootings, as proposed in the WABI version of OCTAL.

- [Manuscript PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Executable finite checks](checks/verify.py)
- [Lean statement inventory](docs/REPORT.md)
- [Source review and credits](docs/PRIOR_WORK.md)
- [Pinned standalone Palomar source archive](submission.zip)

Run `python3 checks/verify.py` for finite lineage-count, split-retention and length-allocation checks. Lean v4.37.0-rc1 and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` are pinned. Six library proofs remain unfinished. Lean and Comparator compilation were deferred.
