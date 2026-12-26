# huber2022.2 · Practical speed-up from updating extremal path lengths

Huber et al. ask how much time one saves by updating shortest and longest distances after reducing a pendant piece of an unrooted level-two network. We reconstructed the same networks using one candidate selector and three mutable states. Each treatment kept its extrema indexed. The two full states also maintained every path-length occurrence, or one frequency for each distinct length. [Manuscript](paper.pdf) · [TeX](paper.tex) · [Original question, Section 6](https://doi.org/10.1016/j.dam.2021.09.026)

| Largest measured case | Median expanded / extrema reconstruction time | Median histogram / extrema reconstruction time |
|---|---:|---:|
| Balanced tree, 48 leaves | 1.05× | 1.02× |
| One theta, 48 leaves | 1.00× | 0.99× |
| Eight reduced three-port thetas, 10 leaves | 3.73× | 1.05× |
| Nine two-port diamonds, 2 leaves | 46.24× | 1.06× |
| Seven diamonds on a four-leaf tree | 6.59× | 1.09× |

On the reduced eight-blob chain the expanded update phase alone took 69.30× as long as the extremal update phase. Search and assembly account for the smaller total ratio. The substantial gap in the unreduced diamond families describes a supplementary setting beyond the original article's two-attachment exclusion. The panel measures implementation costs for five deterministic families. The experiment uses its own controlled implementation. Mol’s thesis is the historical multiset baseline, and its repository record supplies the PDF. [Mol's thesis](https://resolver.tudelft.nl/uuid:7b0f3919-0e78-4264-9e8f-028cf3fcde31)

## Data and replication

The [protocol](protocol.md) specifies the graph panel, size caps, warm-up, pairing and timer boundaries. The [raw trials](data/trials.csv) record 12 complete paired repetitions per measured host, or 756 timed runs. The [case inventory](data/cases.csv) includes the four skipped hosts and their projected occurrence counts. [Hardware and runtime metadata](data/machine.json), [all medians and paired interquartile ranges](data/summary.csv), and the [scaling plot](data/ratios.pdf) accompany the measurements.

Run these commands inside this directory in the repository, with the sibling projects vaniersel2020.5-path-multiplicity-reconstruction, huber2022.1-level-two-distance-reconstruction and huber2022.3-macaron-suppression present.

```sh
uv run --no-project --with networkx==3.6.1 python verify.py
taskset -c 2 env PYTHONHASHSEED=0 uv run --no-project --with networkx==3.6.1 python benchmark.py --out /tmp/benchmark-repeat
python analyze.py --data /tmp/benchmark-repeat
```

The benchmark requires Linux processor affinity and uses CPU 2 in the published run. The raw measurements come from CPython 3.13.5. The default output directory is `data`; the example directs a repeat into a different directory. The independent checker compares direct whole-graph path enumeration against the block encoder on 27 graphs / 271 taxon pairs, verifies three labelled graph outputs per graph, and tests both complete-data quotient routines on 676 finite polynomial products.

The timing columns have units of nanoseconds. `encode` builds a native input from shared local factors. `recon` runs from that input to an explicit graph. Columns ending in `_cpu_ns` measure process CPU time, and all other timer columns measure wall time. `select` covers shortest-distance normalization, split and candidate search, and common local arm enumeration. `update` covers residual-state maintenance, including its common scalar bookkeeping. `assembly` covers final-edge validation and graph assembly. Total time includes additional function and allocation overhead. The graph and factor preparation columns in the inventory have one timing per host. Counts of bins and occurrences read and written report the sizes of the dividend and quotient cells in each update; they count logical entries, independently of CPU instructions and byte allocation. Each output underwent an untimed labelled-isomorphism check.

## Lean and manuscript

```sh
lake build
lake env lean Audit.lean
python analyze.py
uv run --no-project --with matplotlib==3.10.9 python plot.py
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

The [Lean module](OperationVolume.lean) builds on the literal finite simple-path histograms of [vaniersel2020.5-path-multiplicity-reconstruction](../vaniersel2020.5-path-multiplicity-reconstruction). `support_iff` and `occurrence_count` identify support with path lengths and evaluation at one with path count. `quotient_extrema` and `bridge_update` prove that extremal subtraction agrees with the two ends of the full quotient for nonzero arm and residual factors. For every nonnegative number of serial diamonds, `serial_coeff`, `serial_occurrences` and `serial_bins` prove the exact length coefficient, the expanded size 4^t, and the histogram size t+1. The [axiom audit](Audit.lean) returns only the usual Mathlib foundations. The implementation and measurements are independently tested Python artifacts.
