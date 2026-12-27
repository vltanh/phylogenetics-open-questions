# Adaptive quartet puzzling with IQ-NET

The [paper](docs/paper.pdf) answers [iq-net.2](../../../questions/iq-net.2.json). It combines the released IQ-NET quartet classifier with a balanced insertion search. Each queried quartet contributes one vote per jointly observed locus. The software caches unordered quartets and uses the three split counts to choose a direction. The paper gives a deterministic query bound and a recovery bound for independent loci that permits dependencies among different quartet predictions.

## Run the puzzler

Use the IQ-NET source and topology checkpoint in [native-pins.json](checks/native-pins.json). The native adapter requires PyTorch and NumPy, with the tested CPU versions recorded there. For one aligned FASTA per locus, run this from the package directory:

```sh
python3 checks/sparse_puzzling.py --native /path/to/IQ_Net --alignment loci/*.fasta --trace query-trace.json
```

The command writes an unrooted Newick topology to standard output. It uses alphabetic insertion order by default. Supply `--seed` for a reproducible shuffle. Only jointly represented loci contribute votes. A taxon is retained when at least one locus has an unambiguous base for it. Ties are deterministic.

## Verify

`python3 checks/verify.py` runs the exact tests without the native model. `python3 checks/verify.py --native /path/to/IQ_Net --turtle /path/to/Chiari_amnios248genes_nt.nex` repeats the native and turtle tests. The [recorded output](checks/results.json) includes the empirical topologies with the query and split summaries. Source files, weights and benchmark alignments are fetched from their authors and are separate from this package.

From `lean/`, run `lake build SparsePuzzling SparsePuzzling.Solution` and `lake env lean scripts/Audit.lean`. See the [Lean scope](docs/FORMALIZATION.md), [source audit](docs/SOURCE_AUDIT.md), [credits](docs/CREDITS.md) and [standalone archive](submission/palomar-submission.tar.gz).
