# Reproducing the restricted search

Start from [WITCH-NG revision 301643d](https://github.com/RuneBlaze/WITCH-NG/tree/301643d86d5eca66d294ac8a2dc2dd119fa3ef42). The preparation script checks the hashes of the pinned manifest, lockfile and each source file it edits. Both builds use `version = "^0.8"` in the `dependencies.rmp` table and the original lockfile. The control uses the upstream Rust source. The restricted build imports [budget.rs](budget.rs), dispatches in `score_calc.rs`, passes the original batch size to `hmmsearch` for restricted batches and labels the scoring timer accordingly.

## Toolchain

The recorded trials used Linux x86-64, Python 3.14.10, Rust and Cargo 1.85.1, and HMMER 3.4. Put `hmmbuild`, `hmmsearch` and `hmmalign` on `PATH`. The [Bioconda HMMER archive](https://conda.anaconda.org/bioconda/linux-64/hmmer-3.4-h503566f_3.tar.bz2) has SHA-256 `d3c37ebbd6254cded0937c1f3d389f8c8c0ca59986aa61846c476e41a82e3c27`.

From this directory choose an unused build path on disk. Each build uses its own target directory.

```sh
set -eu
job="$HOME/.local/state/agent-scratch/witch-profile-benchmark"
mkdir -p "$(dirname "$job")"
mkdir "$job"
rev=301643d86d5eca66d294ac8a2dc2dd119fa3ef42
curl -fL "https://codeload.github.com/RuneBlaze/WITCH-NG/tar.gz/$rev" -o "$job/source.tar.gz"
echo "c88110eb160f70502bfa82b37c11fdf54df3672bd14507d848db58134ec8e7b4  $job/source.tar.gz" | sha256sum -c -
tar -xzf "$job/source.tar.gz" -C "$job"
python3 prepare.py --baseline "$job/WITCH-NG-$rev" "$job/full"
python3 prepare.py "$job/WITCH-NG-$rev" "$job/limited"
for mode in full limited
do
    (cd "$job/$mode" && cargo build --release --locked --target-dir target)
done
(cd "$job/limited" && cargo test --release --locked --target-dir target)
taskset -c 6,8 python3 evaluate.py "$job/full/target/release/witch-ng" "$job/limited/target/release/witch-ng" "$job/run"
python3 replay.py "$job/run" > "$job/run/replay.csv"
python3 report.py "$job/run/timings.csv"
python3 check.py "$job/run"
python3 full_pairs.py "$job/run"
```

Choose available CPUs on a different host. The replay uses HMMER's tabular output and the default trial setting of two workers. The generated inputs, model files, alignments, logs and traces live under the run directory. The generated cases use identifiers without whitespace, unique query names, an aligned backbone, a matching guide tree and ungapped queries. The patch expects these input conventions and the pinned ensemble layout. Use fresh output paths and leave checkpoints disabled for restricted search. Keep Python assertions enabled.

## Search options

With `WITCH_BUDGET` unset or at least the model count, the modified executable searches the full ensemble. A smaller positive integer selects at most that many models by maximum distinct eight-letter word overlap with a row in each subset. Ties prefer smaller model identifiers. `WITCH_MIN_OVERLAP` defaults to zero. If the best row receives strictly fewer votes, the query visits the full ensemble. Setting the budget to 12 and the threshold to 8 gives the adaptive rule in the paper. The scoring progress display is disabled in restricted mode. The info log reports comparisons, batches and fallbacks. `WITCH_ROUTE_LOG` and `WITCH_SELECTION_LOG` accept new paths for diagnostic JSON. Only restricted search writes a route log. The selection trace lists up to ten adjusted hits per query, in unspecified order.

## Reading the measurements

Run `python3 report.py` and `python3 check.py` for the packaged [timings](timings.csv) and [HMMER replay](replay.csv). The first validates trial pairing, shuffle order, comparison counts, digest agreement and F1 arithmetic. The second tests small residue-pair examples and reconciles the replay ledger with the trials. To compute full-alignment SPFN and SPFP it regenerates the backbone from each seed and adds its unchanged pairs to the true, predicted and correct counts. Each input has equal weight in the average error. The [paper](../docs/paper.pdf) defines the generator, experiment and metrics.

* `budget=0` labels the exhaustive reference. `minimum` is the fallback threshold. The seed plus the zero-based trial index determines the shuffled positions. `seconds` covers the full add process including model construction. `scoring` comes from the internal scoring timer, including routing and adjustment. It excludes initial query loading, training and downstream alignment.
* `truth`, `called` and `correct` count true, predicted and correctly predicted pairs involving at least one query. Lowercase residues are singletons. `alignment` is the SHA-256 digest of the output. `same_bytes` compares it to the audit for its own mode. The full audit runs the restricted binary with the budget set to the ensemble size.
* `reference_hits` and `recovered_hits` measure full selections and their intersection with the method's selections. The same audit supplies every repetition on an input. `reports` counts HMMER reports before selection. For each query the missed mass is the sum of the full normalized weights of selected identifiers absent from the restricted selection. `mean_lost` and `max_lost` summarize it across queries.

The independent full pair check groups residues by true column, predicted column and the intersection of both partitions. Summing the number of unordered pairs in each group recovers the counts directly from the audit alignments.

The independent replay follows the chunk size of 400 for these workloads, checks the restricted report sets and bit scores against the full ones and compares each selected weight against direct mass normalization. These finite checks depend on the printed bit scores. The formal loss bound assumes fixed support counts and a common mass function.
