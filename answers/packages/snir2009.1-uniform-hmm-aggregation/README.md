# Certified beam search and exact state aggregation for NET-HMMs

[Paper](docs/paper.pdf) · [LaTeX](docs/paper.tex) · [Theorem map](docs/theorem-map.tsv) · [Scope](COVERAGE.md) · [Source conventions](RESEARCH.md) · [Verification](docs/AUDIT.md)

A transfer network with $r$ binary choices can have $2^r$ hidden states. The heuristic keeps at most $b$ sources per alignment column, expands their sparse transitions and charges the discarded mass against suffix likelihood bounds. With single-bit changes this requires at most $b(r+1)$ destinations per column. The resulting interval can certify a hill-climbing step or a winner among fitted networks. It bounds posterior errors and can certify a decoded path.

For `snir2009.1` this is a **claimed resolution** of the request for more efficient heuristics in [Snir and Tuller, p. 641](https://doi.org/10.1142/S021972000900428X). Sampling biological data to estimate transfer-length distributions is a separate question. Full-width evaluation can still be necessary for a decisive comparison.

## Run a fit

Use Python 3.10 or later from this directory. The inference examples use the standard library.

```sh
python3 -B checks/mosaic.py
python3 -B checks/quotient.py checks/example.json
python3 -B checks/verify.py
```

[The network example](checks/mosaic.py) fits a temporal network of DNA triples by comparing a change of edge lengths, a change of transfer positions, a transfer insertion and a proposed transition update with the incumbent. The transition proposal has a certified gain. The reported posterior bound is below $0.008$, and the maximum path changes at the first altered column.

[The sparse engine](checks/beam.py) accepts a model with integer state IDs, a normalized prior accessible on selected states, sparse transition rows, column emissions and guaranteed bounds for all states. `scan` computes score and path certificates plus restricted posterior counts. `optimize` compares a dictionary of fitted models and widens unresolved beams. The `limit` argument sets a cap. A positive returned gap bounds the loss relative to the best supplied candidate. Fractions are exact throughout the inference. Decimal output is for display.

## Exact reductions

[The quotient compiler](checks/quotient.py) accepts integer or rational-string probabilities and full emission tables. The bit of index zero is least significant. The JSON fields are `r`, `family`, `initial` and `sites`. Each site supplies `weights` and `emissions`. Use zero event weights for the first site to emit directly from the initial law.

| Family | Event order | Coarsest valid labels |
| --- | --- | --- |
| `symmetric` | Flip each bit in index order | Translation profiles by repeated neighbor pairing |
| `directed` | Bit index, then reset value zero or one | Emission-essential coordinates |
| `source` | Source code, then bit index | Single block for constant emissions, singleton states otherwise |

Equal displayed trees can fail to give an exact reduction. The compiler checks signatures and event maps and retains a certificate of the quotient. It materializes the event tables, so the source-specific option is best used for small instances. The beam engine accepts implicit rows even when the only exact reduction is the identity.

## Verification

The [Lean project](lean/) and [Comparator configuration](lean/palomar/CubeHMM/comparator.json) cover the mathematical statements in the paper. [Reproduction instructions](docs/AUDIT.md) describe the source checks, Lean audit, kernel replay and independent finite tests. The [source archive](palomar-source.zip) includes the manuscript and local verification tools. See its [checksum](palomar-source.zip.sha256) and the [package manifest](MANIFEST.sha256).
