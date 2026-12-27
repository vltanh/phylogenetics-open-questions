# Archives

The [source archive](WeightedOrchardMu-source.tar.gz) contains the pinned Lean project under `WeightedOrchardMu/lean` and the [manuscript](docs/paper.pdf) under `WeightedOrchardMu/docs`. The [package](submission.zip) includes the executable decoders, validation scripts and [manifest](MANIFEST.json).

Run `sha256sum -c submission.zip.sha256` to check the archive. Run `python3 -B checks/build_submission.py` to regenerate the bundles and verify the embedded files. The [proof map](docs/FORMALIZATION.md) describes the [Comparator targets](lean/palomar/WeightedOrchardMu/comparator.json).
