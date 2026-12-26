# Archive and proof interface

The archive `submission.zip` contains the manuscript, Lean project and checkers under `fastmulrfs.1-adversarial-margin/`. The file `SHA256SUMS` covers the source contents. The digest of the ZIP is in `submission.zip.sha256`.

The [configuration](lean/palomar/FastMulRFS/comparator.json) compares [FastMulRFS.Challenge](lean/palomar/FastMulRFS/Challenge.lean) and [FastMulRFS.Solution](lean/palomar/FastMulRFS/Solution.lean). The [target list](checks/targets.json) and [metadata](lean/palomar/FastMulRFS/formalization.yaml) give the manuscript correspondence. The Challenge imports definitions through [CoverageDefs](lean/FastMulRFS/CoverageDefs.lean).

Run `python3 checks/verify_package.py` to check the archive against this tree. Run `python3 checks/package.py` to regenerate it from reviewed sources. The [audit](AUDIT.md) lists the build and verification commands.
