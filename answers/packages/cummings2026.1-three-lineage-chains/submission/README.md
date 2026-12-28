# Serial 2-cycles and quintet observations

The [archive](source.zip) contains the Lean project in `lean/`, the manuscript and proof map in `docs/`, and the executable checks. The project uses `lean/formalization.yaml` and `lean/palomar/TwoCycleChains/comparator.json`. The [verification record](verification.json) states the scope of the checks.

From this directory run `sha256sum -c SHA256SUMS`. The [manifest](manifest.json) gives the toolchain and source digests. From the extracted archive directory run `sha256sum -c /path/to/source-files.sha256` using the [file list](source-files.sha256) here. The extracted file `VERIFICATION.md` gives replay commands. From the catalogue package root, `python3 -B checks/archive.py` compares the archived files to the working source.
