# Standalone Palomar source archive

Extract [submission.zip](submission.zip) for the manuscript, reference implementation, exact checks and pinned Lean project. The Challenge, Solution, Comparator configuration and metadata are in [lean/palomar/CriticalIndel](lean/palomar/CriticalIndel/). Lean pins leanprover/lean4:v4.37.0-rc1 and Mathlib commit 31ce06eaadf4a200c0e1407c5f10953cf606b8f8.

From the package directory, run the exact checks, rebuild the archive and verify the solution declarations.

~~~sh
python3 -B checks/verify.py
python3 -B checks/build_submission.py
sha256sum -c submission.zip.sha256
cd lean
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
~~~
