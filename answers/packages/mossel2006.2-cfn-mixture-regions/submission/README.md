# Standalone Palomar source

Extract the archive and use the extracted `lean/` directory as the project root. The Challenge, Solution, Comparator configuration and alignment metadata are under `lean/palomar/MixtureRegions/`. Seven Lean library proof bodies are unfinished. Compilation and Comparator were deferred.

Verify the archive with `sha256sum -c SHA256SUMS` in this directory. Recreate it with `python3 checks/package_submission.py` from the package root.
