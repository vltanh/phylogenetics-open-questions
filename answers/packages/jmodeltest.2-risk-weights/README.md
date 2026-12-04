# Decision-theoretic jModelTest weights

Draft answer to [jmodeltest.2](../../../questions/jmodeltest.2.json). DT scores alone can coincide for different state probabilities. With exact scores and the fitted branch-distance matrix, one can reconstruct the model mass at every distinct fitted vector. The package also gives a score-based rule for action weights under a stated regret budget.

- [Draft paper PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source and literature audit](docs/RESEARCH.md)
- [Python prototype](src/risk_weights.py) and [synthetic checks](checks/verify.py)
- [Lean and Palomar statement map](SUBMISSION.md)
- [Standalone source archive](submission.zip), [checksum](submission.zip.sha256), and [manifest](MANIFEST.json)

Run `python -B checks/verify.py` with Python 3.10 or later. The inverse tests and class bounds use rational examples. The regret code uses log-sum-exp and numerical bisection. Lean and Comparator were deferred.

David Posada posed the weighting question. Vladimir Minin, Zaid Abdo, Paul Joyce, and Jack Sullivan formulated the DT risk. The-Anh Vu-Le directed this contribution, and OpenAI Codex assisted with the research, proofs, implementation, checks and Lean draft.
