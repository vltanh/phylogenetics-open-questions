# Consistency of the whole near-optimal alignment set under independent deletions

Draft partial answer to [durand1996.3](../../../questions/durand1996.3.json). The [paper](docs/paper.pdf) characterizes when the entire fixed-factor near-optimal alignment class can recover realized positional homology under a fixed independent deletion model with positive probability of a full retained row. The statistical obstruction applies even with full knowledge of the ancestral word and deletion law. [Source audit](docs/sources.md)

The result uses a fixed finite ancestral word, independent rows and deletion alone. It treats ambiguity among supported embeddings of the same observed row. An additive scoring scale can fail even when the same objective's exact optimizers recover the true homologies. More general evolutionary and functional notions of alignment remain open.

The executable check uses the Python 3.10+ standard library. It exhausts small deletion masks, exact rational finite risks, alignments, and scores.

```sh
python checks/verify.py
```

See the [recorded exact counts](checks/results.json). The pinned [Palomar source archive](palomar-source.zip) includes the manuscript, checker, draft Lean, Challenge and Solution files and Comparator configuration. Thirteen Lean proofs remain unfinished. The draft states the lower bound for deterministic estimators, and the manuscript extends the same argument to independent randomization. Lean compilation and Comparator execution were deferred.
