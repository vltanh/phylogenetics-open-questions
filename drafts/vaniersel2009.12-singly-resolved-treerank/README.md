# Minimum level with one rooted triplet per triple

The variable-cap problem stays NP-complete when the table gives exactly one resolution on every triple. A deterministic expansion preserves minimum level and minimum total reticulation count. A uniformly random table on (n) labels needs level (n-O(\log n)) with high probability. Exact reflection on the same input class is decidable in cubic time.

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Literature and checks](docs/REPORT.md) · [Standalone Palomar source](lean/palomar/SingleResolution/formalization.yaml)

```shell
python3 checks/check_encoding.py
python3 checks/verify.py
python3 checks/certificate.py input.txt -t 2
```

Input consists of integer triples with the outgroup last. The certificate command reports a lower bound for total reticulations and checks whether it transfers to level. The optional `--subset-dp` computes a stronger exponential deletion-order bound. The reduction in `checks/encode.py` is provided as a cell-query function because writing its entire polynomial-size output is expensive. All five Lean proofs are explicitly unfinished; compilation is deferred.
