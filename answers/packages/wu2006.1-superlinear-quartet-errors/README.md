# Hardness of minimum quartet inconsistency above a linear error budget

**Claimed.** Wu, You and Lin asked whether their polynomial algorithm for complete minimum quartet inconsistency with linearly many errors extends to quadratically many. For every fixed $\epsilon>0$, exact optimization is NP-hard even if the input includes a tree making at most $n^{1+\epsilon}$ errors. Every four-taxon set has exactly one observed topology of unit weight.

The reduction uses the published NP-hardness of minimally dense rooted triplet inconsistency. Adding distinct outgroup leaves repeats each rooted observation. All remaining quartets have fixed fillings. Every optimal tree displays the planted scaffold, and integer division of the padded optimum recovers the source optimum. On these promised instances, even a feasible tree within $(1-\delta)n$ additive errors of optimum is NP-hard for each fixed $0<\delta<1$. Under ETH, polynomial time is also excluded for $n(\log n)^a$ errors for all sufficiently large fixed $a$.

[Original question](https://doi.org/10.1016/j.ipl.2006.05.013) · [Source hardness, Corollary 3](https://doi.org/10.1016/j.dam.2010.03.004) · [Draft paper](docs/paper.pdf) · [LaTeX source](docs/paper.tex)

[The reduction](checks/reduction.py) takes a complete list of rooted triplets and streams the resulting quartet table. Each input row `[a,b,c]` requests `ab|c`. Its arguments are the original label count, number of pad leaves, and path to the JSON list or `-` for standard input.

```sh
python3 checks/reduction.py 4 2 - <<'JSON'
[[0,1,2],[0,1,3],[0,2,3],[1,2,3]]
JSON
python3 -B checks/verify.py
```

The executable checks test 108,675 tree–profile pairs, including every optimum on each small instance. [The verification record](docs/VERIFICATION.md) lists the formal coverage. Eleven [Lean proof bodies](lean/PaddedQuartets/Results.lean) and a [Palomar package](lean/palomar/PaddedQuartets/formalization.yaml) are included. The original pinned build, all eleven targets, the whole-library axiom audit and actual con-ron/NanoDa/Lean replay now pass. [Measured receipt](checks/root-verification.json).
