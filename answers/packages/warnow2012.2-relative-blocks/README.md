# Consistent tree estimation from unaligned words by relative block correlations

This draft addresses [Warnow's question](../../../questions/warnow2012.2.json) about consistent tree inference with substitutions and indels at the scale of hundreds to thousands of sequences.

The estimator partitions each unaligned sequence at the same relative positions. Its bin count depends on the shortest observed word. A clipped cosine between vectors of signed bin sums gives an additive distance estimate after taking the negative logarithm. The method needs no ancestral length, rate grid, alignment or guide tree.

The [paper](docs/paper.pdf) proves consistency as root length increases on each fixed binary tree. Each letter produces an ordered random word with at most one homolog, with independent state-neutral layouts, finite second length moments, fair inserted signs and positive branch lengths. [The proof map](docs/FORMALIZATION.md) specifies the formal inputs and explains how the direct rooted-triple theorem and the neighbor joining application differ.

The [simulation records](checks/results.json) include 1,024 and 2,048 taxa. At 2,048 taxa the program recovered 2,022 of 2,045 internal splits. At 1,024 taxa and the higher substitution and indel rates, it recovered 720 of 1,021. These are finite synthetic tests. Accuracy on empirical data, joint alignment, rate estimation and accuracy bounds uniform in taxon count are outside the claim.

## Running the estimator

From the package directory, compile the [estimator](src/relative.cpp) and [simulator](checks/simulate.cpp) with a C++20 compiler. The benchmark streams generated FASTA into the estimator and scores full-label internal splits only in the evaluator.

```sh
mkdir -p "$HOME/.local/state/agent-scratch"
build="$(mktemp -d -p "$HOME/.local/state/agent-scratch")"
export TMPDIR="$build"
g++ -std=c++20 -O3 src/relative.cpp -o "$build/relative"
g++ -std=c++20 -O3 checks/simulate.cpp -o "$build/simulate"
python3 -B checks/benchmark.py "$build" 10 120000 9175 64 64 2048
```

The arguments following the build directory are tree height, root length, seed, deletion, insertion and flip numerators. Each probability has denominator 65,536. The length-changing events are mutually exclusive for a given parent letter. A flip applies to its surviving homolog.

The estimator accepts FASTA on standard input with distinct simple labels and binary symbols. It prints an unrooted Newick tree on standard output and diagnostics on standard error. Use at least three taxa. Names may contain ASCII letters, digits, dots, underscores and hyphens. The optional [DNA encoder](src/purine.py) maps A and G to 1 and C and T to 0. It rejects gaps and ambiguous bases. The nucleotide guarantee requires balanced sign classes with the projected transition law in the paper.

```sh
"$build/relative" < binary.fasta
set -o pipefail
python3 -B src/purine.py < dna.fasta | "$build/relative"
```

## Verification

Use Python 3.11 or later, C++20 and the [pinned Lean toolchain](lean/lean-toolchain). The full experiment replay compares all fields except wall time. The brief check tests the estimator, seed reproducibility, model identities and agreement of the measured table with the [TeX](docs/paper.tex).

```sh
sha256sum -c MANIFEST.sha256
python3 -B checks/verify.py
python3 -B checks/verify.py --full
python3 -B checks/package.py
python3 -B lean/scripts/sync_targets.py --check
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 -B checks/comparator.py
```

The [Challenge](lean/palomar/RelativeBlocks/Challenge.lean) contains statement placeholders. The [Solution](lean/palomar/RelativeBlocks/Solution.lean) uses the [library](lean/RelativeBlocks/Main.lean). The [Comparator configuration](lean/palomar/RelativeBlocks/comparator.json), [alignment](lean/palomar/RelativeBlocks/formalization.yaml) and [standalone Lean archive](submission.zip) specify the proof targets.

## Sources

Tandy Warnow posed the [question](https://doi.org/10.1371/currents.RRN1308). The-Anh Vu-Le directed the investigation. [Daskalakis and Roch](https://doi.org/10.1214/12-AAP852) compare observable and ancestral blocks. [Ganesh and Zhang](https://doi.org/10.1145/3313276.3316345) prove growing-tree guarantees in a restricted indel model. [Atteson](https://doi.org/10.1007/PL00008277) gives the safety guarantee used for neighbor joining. [Gupta, Zaharias and Warnow](https://doi.org/10.1093/bioinformatics/btab555) evaluate large alignments conditional on a fixed guide topology.
