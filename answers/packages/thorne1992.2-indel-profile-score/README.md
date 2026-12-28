# Indel-rate profiling and the cost of fixing base frequencies in statistical alignment

**Partial** for [thorne1992.2](../../../questions/thorne1992.2.json).

For stationary TKF91 every positive-likelihood interior local maximum with a free substitution mixture satisfies $\lambda/\mu=N/(N+2)$ at total length $N$. With a fixed transition matrix a singleton row can violate conditional stationarity at this ratio. For homogeneous TKF92 with positive fragment continuation, explicit pairs of length $16k$ per row have unrestricted likelihood supremum at least $(101/100)^k$ times the supremum at pooled base frequencies for $k\ge6$, even after optimizing the remaining parameters.

For the TKF92 examples, the ancestral block is `AAAAAAAGGGGGGGCT` and the descendant block is `AAAAAAAGGGGGGGAG`. Each block repeats $k$ times. Even at $k=1$, optimizing the base frequencies improves the supremum by a factor of at least $2001/2000$. The comparison uses the same positive normalization for each composition and requires no maximizer.

The loss concerns the global joint likelihood in the homogeneous fragment model. The construction isolates the cost of pooled composition even with a free birth rate. It leaves open the separate cost of the rate restriction at positive continuation, typical sampling bias and uncertainty calibration.

## Correspondence

Lean proves the TKF91 recurrence and score results and the TKF92 profile inequalities for finite distributions of pairings with the prescribed probability of singleton fragments and no indels. It derives the substitution expansion and the likelihood lower bound. The paper identifies these distributions from the continuous-time model and interprets the suprema.

See the [paper](docs/paper.pdf), [source and theorem map](docs/paper.tex), [model sources](SOURCES.md) and [verification](VERIFICATION.md).

## Reproduction

Install the dependencies in `checks/requirements.txt` and use the toolchain pinned in `lean/lean-toolchain`.

```sh
python checks/verify.py
python checks/profile.py --total-length 12 --rho 0.7 --b 0.2 --e 0.6
python lean/scripts/sync_palomar.py --check
python checks/package.py --check
cd lean
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/IndelProfile/comparator.json
```

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.
