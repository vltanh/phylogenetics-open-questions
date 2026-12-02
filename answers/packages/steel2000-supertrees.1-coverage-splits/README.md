# A near-linear conservative supertree from equal taxon coverage

The rule returns a single unrooted tree on the union of the source leaves, independently of input order and equivariantly under taxon renaming. On incomplete profiles it preserves every split with a side contained in a taxon coverage class seen with an outsider, provided at least one source observes the split nontrivially and every source with sufficient coverage displays its restriction. On common leaf sets it gives strict consensus. The deterministic time bound is \(O(M\log(M+1))\) and the memory bound is \(O(M)\), where \(M\) is total input size.

- [Draft manuscript in PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Primary-source audit](docs/sources.md)
- [Implementation and replay](checks/verify.py) and [observed output](checks/results.json)
- [Lean source draft](lean/CoverageSplits/Core.lean) and [standalone Palomar archive](palomar-source.zip)

Replay the implementation and compare its output with the committed JSON.

```sh
python3 checks/verify.py
```

The pinned Lean statements use a split-system representation of reduced unrooted trees. They cover well-formedness and the exact split criterion, source-order and taxon-renaming invariance, equal-coverage strict consensus and an incomplete-coverage caterpillar family. Five proofs are unfinished. The complexity proof and data structures are in the paper and Python replay. Lean and Comparator compilation were deferred.

Steel, Dress and Böcker posed the original question. The paper, code and draft Lean statements were prepared by the Phylogenetics Open Questions contributors with OpenAI Codex (GPT-6) assistance.
