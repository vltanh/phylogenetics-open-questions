# Standalone Palomar source

Extract `submission.zip` and use `lean/` as the project directory. The source archive pins Lean v4.37.0-rc1, Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, and the transitive dependencies in the Lake manifest.

Challenge and Solution expose the same five statements. Solution delegates to the library proof drafts. The operation bound and algorithmic traceback are proved in the manuscript. The five library proofs are unfinished, and the package has only been checked statically. [Formalization metadata](lean/palomar/FragmentWidth/formalization.yaml)

Run `python checks/package.py --check` to check the archive hash, byte contents and declaration mappings.
