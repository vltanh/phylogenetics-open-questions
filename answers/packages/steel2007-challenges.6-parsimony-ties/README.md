# Tie breaking changes the admissibility of maximum parsimony

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof map](docs/SOURCE-BRIDGE.md) · [Exact checks](checks/verify.py)

In the stationary symmetric Poisson model, fixed-priority maximum parsimony is admissible. For at least five taxa and four sites, some deterministic MP rule is dominated by another deterministic MP rule, and every rule giving positive probability to all minimizers is inadmissible. For one site every MP rule is admissible. A support criterion decides admissibility for any specified finite tie convention.

[Steel’s question](../../../questions/steel2007-challenges.6.json) compares the probability of returning the true topology at every positive finite branch vector. A tie convention determines a distribution on the minimizers at each alignment. Admissibility depends only on which trees can receive positive probability. The deterministic switch in Theorem 6 gives opposite answers for deterministic rules in the same experiment. The question about [maximum likelihood](../../../questions/steel2007-challenges.7.json) is separate.

## Verification

The support criterion and fixed-priority theorem are proved for the graph likelihood. The boundary induction assumes class symmetry and triangular limiting laws. The transfer theorems use local score and moment hypotheses in hasPairs or experiments. The manuscript derives these hypotheses from the tree, proves openness, and invokes quantifier elimination. The unconditional stochastic_ties_dominated statement at sixteen sites is a proposition in TreeGoals without a kernel proof.

Use Python 3.10 or later with assertions enabled. The checker tests the limiting distributions and the score comparison on five leaves. For the moment formulas it sums over hidden assignments using rational arithmetic, including a homogeneous clade with a nontrivial internal edge. It checks both signs of the pendant difference and equality.

```sh
python3 -B checks/verify.py
cd lean
lake build
lake env lean scripts/Audit.lean
```

[Lean library](lean/ParsimonyTies/) · [Comparator configuration](lean/palomar/ParsimonyTies/comparator.json) · [Source archive](palomar-source.tar.gz)
