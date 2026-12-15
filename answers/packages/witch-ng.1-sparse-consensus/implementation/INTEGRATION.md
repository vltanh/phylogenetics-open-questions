# Reproducing sparse consensus in WITCH-NG

[WITCH-NG revision 301643d](https://github.com/RuneBlaze/WITCH-NG/tree/301643d86d5eca66d294ac8a2dc2dd119fa3ef42) supplies the dense control. The [sparse module](matching.rs) has the same `solve_matching_problem` signature. [prepare.py](prepare.py) checks the hashes of the relevant source files, adds the sparse module, selects the solver at the existing call site, and times the parallel matching step. It changes the `rmp` dependency table to use `version = "^0.8"` and preserves the lockfile. The test build compares the sparse and reference results against an independent dense recurrence.

## Solver switch

The modified `witch-ng add` reads `WITCH_MATCHER`. It defaults to `sparse`. Setting `dense` selects the upstream solver. Setting `check` runs both on identical maps and rejects any difference in assignments. The check mode is for validation. The remaining stages, including HMM construction, scoring, candidate selection, alignment and insertion formatting, use the pinned implementation.

Provide an aligned backbone without all-gap columns, a corresponding tree and named, ungapped query sequences. Use dimensions representable by the source's index types. The sparse matcher expects finite weights, keys inside the supplied shape, nonnegative columns fitting `i32` and finite accumulated scores. All keys contribute to compression. Only positive keys can match. Aggregating weights in parallel may change rounding across executions.

## Run the experiment

The recorded environment was Linux x86-64 with Python 3.14.10, Rust and Cargo 1.85.1 and [HMMER 3.4](https://conda.anaconda.org/bioconda/linux-64/hmmer-3.4-h503566f_3.tar.bz2). Put `hmmbuild`, `hmmsearch` and `hmmalign` on `PATH`. The HMMER archive has SHA-256 `d3c37ebbd6254cded0937c1f3d389f8c8c0ca59986aa61846c476e41a82e3c27`. Use an unused output directory on disk. From this directory run the following commands, adjusting CPU affinity for the machine.

```sh
set -eu
job="$HOME/.local/state/agent-scratch/witch-consensus-benchmark"
mkdir -p "$(dirname "$job")"
mkdir "$job"
rev=301643d86d5eca66d294ac8a2dc2dd119fa3ef42
curl -fL "https://codeload.github.com/RuneBlaze/WITCH-NG/tar.gz/$rev" -o "$job/source.tar.gz"
echo "c88110eb160f70502bfa82b37c11fdf54df3672bd14507d848db58134ec8e7b4  $job/source.tar.gz" | sha256sum -c -
tar -xzf "$job/source.tar.gz" -C "$job"
base="$job/WITCH-NG-$rev"
python3 prepare.py "$base" "$job/paired"
mkdir "$job/paired/src/bin"
cp grids.rs "$job/paired/src/bin/grids.rs"
(cd "$job/paired" && cargo test --locked --release --target-dir target --bin witch-ng)
(cd "$job/paired" && cargo build --locked --release --target-dir target --bin witch-ng --bin grids)
bin="$job/paired/target/release"
taskset -c 6,8 python3 evaluate.py "$bin/witch-ng" "$job/trials"
taskset -c 6 "$bin/grids" > "$job/grids.csv"
python3 report.py --pipeline "$job/trials/timings.csv" --grids "$job/grids.csv"
mkdir "$job/control"
cp -r "$base/src" "$base/Cargo.lock" "$job/paired/Cargo.toml" "$job/control/"
(cd "$job/control" && cargo build --locked --release --target-dir target --bin witch-ng)
taskset -c 6,8 python3 control.py "$job/control/target/release/witch-ng" "$job/outputs" --ledger "$job/trials/timings.csv"
```

Keep Python assertions enabled. [evaluate.py](evaluate.py) writes the inputs, trained models, reference outputs, process logs and measured alignments under the trials directory. [control.py](control.py) regenerates the inputs, runs the original source separately and compares output digests. A local run can change times and may change output bytes if parallel sums round differently. Inspect any disagreement before interpreting timings.

## Read the saved data

`python3 report.py` reads [timings.csv](timings.csv) and [grids.csv](grids.csv). Each paired speedup divides the dense time by the sparse time for one input and trial. Summaries give medians and observed ranges. The pipeline ledger uses nanoseconds. `wall_ns` includes process startup through exit. `matching_ns` covers the call to the worker pool through collection of the query assignments. The audit digest is from the separate `check` run. `truth`, `called` and `correct` count residue pairs involving at least one query, treating lowercase insertions as singletons. They provide an extra check of output fidelity. F1 is twice the correct count divided by the sum of the true and called counts.

The grid experiment times owned copies of the same map. Map cloning precedes the timer and the identity check follows it. The [paper](../docs/paper.pdf) gives the workloads and measurement conditions.
