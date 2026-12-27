# Package contents

[The Lean archive](CuttableEncoding-source.tar.gz) expands to the
pinned project under `CuttableEncoding/`. The comparison files are in
`palomar/CuttableEncoding/` relative to its root. The complete
[package](submission.zip) includes that archive, the Lean sources under
`lean/`, the manuscript and proof map under `docs/`, the reconstruction
program and the checks. Resolve the manuscript reference in
[formalization.yaml](lean/palomar/CuttableEncoding/formalization.yaml)
in the complete package.

Use [the Lean instructions](lean/README.md) to build, audit and check
the theorem statements. From this directory the following commands
exercise the graph examples and validate the archives without writing
to them.

```sh
python3 -B checks/verify.py
python3 -B checks/build_submission.py --check
```

Run `python3 -B checks/build_submission.py` to regenerate the archives,
[manifest](MANIFEST.json) and [checksum](submission.zip.sha256). The
script checks the interfaces and archive contents. Compilation and
Comparator are separate steps.
