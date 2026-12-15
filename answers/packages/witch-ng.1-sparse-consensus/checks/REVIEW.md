# Checking the matcher

The [pinned dense matcher](https://github.com/RuneBlaze/WITCH-NG/blob/301643d86d5eca66d294ac8a2dc2dd119fa3ef42/src/matching.rs) has Git blob `52b893343040660775c1b6166ab98dd59274d928`. The [integration script](../implementation/prepare.py) compares it with the sparse solver and the independent dense recurrence on compressed grids and seeded binary64 cases. The boundary tests include a zero key and an absorbed increment at $2^{53}$. Overflow in the sparse candidate sum is rejected.

[verify.py](verify.py) checks rational weights, binary64 cases, HMM ensembles and the single-chain scale example. [independent_selector_check.py](independent_selector_check.py) enumerates prefixes on small grids and compares the selected endpoint against literal dense traceback.

The [protocol](../implementation/INTEGRATION.md) specifies the release build and isolated and end-to-end timers. [report.py](../implementation/report.py) validates the paired measurements and alignment digests. The separate upstream [control](../implementation/control.py) checks the generated workloads using the original source. The integration benchmark includes HMM fitting and profile search. Grid timings isolate consensus on unit-weight maps.
