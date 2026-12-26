# Submission and proof scope

The standalone archive contains the TeX and PDF, Python implementation and checks, Lean project, and Palomar metadata. Lean is pinned to `v4.37.0-rc1` and Mathlib to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The lockfile pins the transitive Lean dependencies. Python uses only its standard library.

Regenerate the archive with `python checks/package.py` and verify it with `python checks/package.py --check`.

The challenge and solution modules have thirteen identical unfinished targets covering the score equivalence, duplicate compression, monotonicity, product paths and optimum values, single-window selection, work-factor formulas, optimal input groups, and the restricted and unrestricted witness scores. The draft Lean optimization theorem takes labeled group graphs that realize the block languages as hypotheses. The manuscript constructs those graphs, describes the longest-path recurrence, and accounts for arithmetic and traceback. Lean elaboration, kernel verification, and Comparator compilation are deferred.

The executable checks compare compressed and uncompressed optima against independent literal alignment enumeration on 18 small cases. Sixteen candidate window scores also agree with exhaustive enumeration. Eight synthetic family examples include a 400-row instance with a 30,000-point repair in a 4-by-3 product table. BAliBASE reference accuracy and complete Divide-ant-msa runtime are outside those checks.
