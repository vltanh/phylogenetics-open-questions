# Adaptive quartet puzzling with IQ-NET

The [paper](docs/paper.pdf) answers [iq-net.2](../../../questions/iq-net.2.json). It combines the released IQ-NET quartet classifier with a balanced insertion search. Each queried quartet contributes one vote per jointly observed locus. The software caches unordered quartets and uses the three split counts to choose a direction. The paper gives a deterministic query bound and a recovery bound for independent loci that permits dependencies among different quartet predictions.

## Run the puzzler

Use the IQ-NET source and topology checkpoint in [native-pins.json](checks/native-pins.json). The native adapter requires PyTorch and NumPy, with the tested CPU versions recorded there. For one aligned FASTA per locus, run this from the package directory:

```sh
python3 checks/sparse_puzzling.py --native /path/to/IQ_Net --alignment loci/*.fasta --trace query-trace.json
```

The command writes an unrooted Newick topology to standard output. It uses alphabetic insertion order by default. Supply `--seed` for a reproducible shuffle. Missing loci contribute no votes, and ties are deterministic.

## Verify

`python3 checks/verify.py` runs the exact tests without the native model. `python3 checks/verify.py --native /path/to/IQ_Net --turtle /path/to/Chiari_amnios248genes_nt.nex` repeats the native and 248-locus turtle tests. The [recorded output](checks/results.json) includes all ten empirical topologies with the query and split summaries. Source files, weights and benchmark alignments are fetched from their authors and are separate from this package.

The [Lean inventory](docs/FORMALIZATION.md) lists six unfinished proof targets. Lean and Comparator compilation are deferred. The standalone Palomar archive includes the draft code, proof text and reference checks.

Chen Yang and coauthors developed IQ-NET. Strimmer and von Haeseler introduced quartet puzzling, and IQPNNI and the query-complexity literature establish related insertion techniques. Chiari and coauthors supplied the benchmark. The-Anh Vu-Le directed this work with OpenAI Codex assistance. [IQ-NET](https://doi.org/10.1016/j.ympev.2026.108744) [Turtle dataset](https://doi.org/10.5061/dryad.87b01fq0)
