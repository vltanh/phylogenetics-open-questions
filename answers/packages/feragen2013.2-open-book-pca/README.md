# Exact free-endpoint principal geodesics in two-dimensional open books

**Result status Partial.** The finite exact algorithm solves weighted PC1 on \(\mathbb R\times\operatorname{Spider}_k\) for any finite \(k\ge 2\). Both endpoints are free. The unrestricted BHV problem and higher-dimensional spines remain open.

Exact metric projections give a quadratic objective in the crossing-line intercept. Eliminating that intercept yields rational functions with stationary polynomials of degree at most six. Guard roots, stationary roots, constant-branch samples and the horizontal and vertical fits include a global optimum. The projected observations determine a finite optimal segment.

- [Manuscript](docs/paper.pdf)
- [Lean theorem targets](lean/palomar/BookPCA/comparator.json)
- [Standalone package](submission.zip)

Lean, NanoDa and verified Con-Ron accepted all 35 theorem interfaces, including compactness, the exact finite candidate search and endpoint recovery. The implementation performs root isolation and arrangement enumeration. The manuscript explains the exact algebraic output and chart applicability.

Install the pinned Python dependencies in a virtual environment, then run the example. The exact result has objective 7 and endpoints on pages 1 and 0.

```sh
python3 -m pip install -r algorithm/requirements.txt
python3 algorithm/book_pca.py algorithm/example.json
```

JSON coordinates and weights accept rational strings and exact decimals. Page identifiers are integers. Use `--exhaustive-regimes` to replay the full regime family or `--certificate PATH` to save the selected candidate's exact algebraic record.

Build the Lean project from the standalone package.

```sh
sha256sum -c MANIFEST.sha256
cd lean
lake build
```
