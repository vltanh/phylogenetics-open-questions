# What the canonical LCA DAG can repair

Under (X1), the unique greatest subset of an input relation realized by its canonical DAG deletes exactly the comparisons whose endpoints become equal in plus closure despite having no raw return path. A sharp family has canonical optimum one and unrestricted optimum all but one. The closure proof behind a deleted edge also gives a sound branching certificate for exact repair.

- [Paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source audit](RESEARCH_NOTE.md) and [verification](VERIFICATION.md)
- [Standalone Palomar source](palomar-source.zip) and [checksum](palomar-source.sha256)

The solver accepts a JSON object with string leaf names and raw ordered comparisons of singleton or two-leaf labels. It prints the canonical repair after removing edges forbidden by (X1), and one conflict on the original residual if present. The optional exact mode may take exponential time.

```bash
python code/solve.py examples/one-bridge-chain.json --exact
python checks/verify.py
```

The Lean project verifies the greatest retained subrelation in the closure model, the existence of an inclusion-minimal core for a designated bad edge, and exact deletion-budget branching. The LCA representation and sharp gap construction are in the manuscript.
