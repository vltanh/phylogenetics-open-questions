# Standalone source distribution

The [archive](submission.zip) contains the paper, program, finite checks, Lean library, benchmark and [payload manifest](MANIFEST.json). The [Lean toolchain](lean/lean-toolchain) and [dependency revisions](lean/lake-manifest.json) pin the build environment.

From the package root or an extracted copy, run the commands below.

```sh
python3 -B checks/verify.py
python3 -B lean/scripts/sync.py --check
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 -B checks/comparator.py
```

The [Challenge](lean/palomar/InversionMoments/Challenge.lean) contains the benchmark placeholders. The [Solution](lean/palomar/InversionMoments/Solution.lean) uses the proof library. The [verification guide](docs/REPORT.md) describes the targets in the [Comparator configuration](lean/palomar/InversionMoments/comparator.json).

Run `python3 -B checks/package.py` to compare the archive against the source. To regenerate the distribution and checksum lists from the source, use `python3 -B checks/build_submission.py`.
