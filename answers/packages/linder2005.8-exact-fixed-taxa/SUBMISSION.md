# Source archive

The package includes the [paper](docs/paper.pdf), [TeX](docs/paper.tex), [arithmetic checks](checks/verify.py) and [Lean project](lean/). The project pins its toolchain and dependencies in the Lean and Lake files. The license is [Apache 2.0](LICENSE).

[Challenge](lean/palomar/FixedTaxonLikelihood/Challenge.lean) imports definitions and states the targets. [Solution](lean/palomar/FixedTaxonLikelihood/Solution.lean) supplies their proofs. See the [Comparator specification](lean/palomar/FixedTaxonLikelihood/comparator.json), [formalization metadata](lean/palomar/FixedTaxonLikelihood/formalization.yaml) and [verification instructions](docs/FORMALIZATION.md).

The [archive](submission.zip) includes the manuscript, source and checks. Compare it to the directory with `python3 -B checks/package.py`. The [manifest](MANIFEST.json) gives the byte lengths and SHA-256 hashes of the source files. The [archive digest](submission.zip.sha256) covers the complete ZIP file.
