# An explicit fifth-root ETH lower bound for complete quartet inconsistency

This draft answers `lin2026-logarithmfree.2`. It gives a deterministic reduction from sparse 3-SAT with $N$ variables to complete unweighted minimum quartet inconsistency with $O(N^2)$ taxa and budget $k=O(N^5)$. Under ETH this excludes deterministic $2^{o(k^{1/5})}n^{O(1)}$ time. The fourth-root optimality question remains open in this draft.

- [Manuscript PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Reference implementation](eth_completion.py), [examples](examples/), and [checked results](checks/results.json)
- [Lean draft](lean/QuartetCompletion/Main.lean) and [standalone Palomar archive](submission/palomar-submission.tar.gz) with [SHA-256](submission/SHA256SUMS)

The reference implements the first reduction to 3-Set Splitting and the final dense completion from incomplete quartet consistency. The manuscript cites the remaining linear-size reductions through Betweenness. For the final step, list the original taxon labels and the specified quartets `[a,b,c,d]`, each denoting `ab|cd`. By default the script prints the output sizes and budget. The stream begins with these data and then gives one quartet on each line.

```sh
python3 eth_completion.py examples/four-points.json
python3 eth_completion.py examples/four-points.json --stream
python3 eth_completion.py examples/sat.json --monotone-nae
python3 checks/verify.py
```

The checker tests both normalizations with independent tree-distance scoring and verifies the completed error formula on fully enumerated small original instances. Lean states the finite color balances, crossing count, affected-quartet count, representative average, and output-budget bounds. The complete tree representation and reduction proofs are in the manuscript. Seven Lean theorem bodies are unfinished. Lean and Comparator compilation were deferred.

Chuang-Chieh Lin posed the question. The-Anh Vu-Le directed the draft with OpenAI Codex assistance.
