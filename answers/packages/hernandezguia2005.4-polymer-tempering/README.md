# Parallel tempering for polymer sequence alignment

This package implements the proposal in Hernández-Guía, Mulet and Rodríguez-Pérez, Sec. V, p. 031915-8. It uses the sum-of-pairs energy in Eqs. (1)–(3) with gap runs measured after removing pairwise double-gap columns. The local proposals are a symmetric version of the insertion, motion and deletion moves in Fig. 3. Fixed-temperature replicas update in parallel and exchange whole alignments. [Original paper](https://doi.org/10.1103/PhysRevE.72.031915)

The [paper](docs/paper.pdf) gives exact two-row ladder calibration, including the smallest number of rungs on a prescribed candidate grid, and a worst-start example. On two explicit PAM250 words, the time to produce a WW pairing can grow exponentially even with a uniform hot chain and neighboring swap acceptance at least $e^{-1}$. The theorem starts replicas independently from Gibbs distributions restricted to alignments without WW. It concerns the local moves and full-alignment exchanges. Comparative benchmarking and the behavior from a particular initialization remain open.

## Run the sampler

Python 3.10 or later is sufficient. From this directory, run a three-row example with two process workers and record cold samples in a new file.

```sh
python checks/temper.py WAA AAW AWA --bases 1,3/4,1/2 --gap 3 --singleton 2 \
  --rounds 60 --steps 20 --workers 2 --seed 17 --samples cold.jsonl --burn-in 20 --thin 4
```

Inputs are protein words. Each Boltzmann base is $r=e^{-\beta}$, in hot-to-cold order. The base $1$ gives a uniform alignment law. `--initial` accepts one gapped row per input word, at equal widths. Initial alignments otherwise align the left ends and pad on the right. Each round records the current cold alignment after local updates and the scheduled exchanges. `--burn-in` counts discarded rounds, while `--thin` sets the interval between saved records. The JSON summary includes best round-endpoint alignments and swap counts. The labels in `cold_label_visits` follow swapped configurations through the rungs.

For two words, use `--target` to interpret the list of bases as a candidate grid. The calibration selects the fewest rungs while keeping the two endpoints. It compares exact rational probabilities internally. The JSON summary displays the probabilities as decimals.

```sh
python checks/temper.py WAA AAW --bases 1,19/20,9/10,17/20,4/5 --target 3/5 --rounds 20
python checks/verify.py
```

The executable uses the embedded NCBI PAM250 integer table with the signs reversed for energy minimization. [NCBI matrix](https://ftp.ncbi.nlm.nih.gov/blast/matrices/PAM250)

## Checks and formalization

The Python checks enumerate the local graph, compare independent projected scores, verify exact finite product stationarity, compare the greedy grid result to an independent shortest-path computation, count the gate in finite examples, and check serial and two-worker execution.

The [Lean draft](lean/PolymerTempering/Main.lean) has 12 unfinished proofs. The Palomar files give the matching declarations, pinned Lean and Mathlib, and comparator configuration. Lean compilation and Comparator are deferred. The [submission archive](submission/palomar-submission.tar.gz) includes the paper, source and checks.

M. Hernández-Guía, R. Mulet and S. Rodríguez-Pérez introduced the model and posed the task. The-Anh Vu-Le directed the research. OpenAI Codex developed the mathematical draft, implementation, exact checks and Lean statements.
