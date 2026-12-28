# Source archive

`submission.zip` contains the paper, Lean project, metadata, verification programs, receipts and `SHA256SUMS`. The project root in the archive is `pardi2015.2-nelp-recognition/lean`. The configuration is [comparator.json](lean/palomar/NelpRecognition/comparator.json).

In the catalogue checkout run

```sh
sha256sum -c submission.zip.sha256
python3 -B checks/build_submission.py --check
```

In an extracted package run `sha256sum -c SHA256SUMS` and the [reproduction commands](README.md). Lake dependencies follow `lean/lake-manifest.json`. The archive omits local caches and build products. To reproduce the archive from the package inputs run `python3 -B checks/build_submission.py`.
