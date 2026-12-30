# Minimum deep coalescence with repeated copies and incomplete genes

**Claimed** for [zhang2011.3](../../../questions/zhang2011.3.json).
For rooted binary genes, let `k` be the total extra-lineage budget.
A single gene covering all species suffices for a fixed-parameter
algorithm in `k`, regardless of the number of copies of a species.
For unrestricted incomplete coverage the problem is W[2]-hard in `k`
by the [triplet reduction](docs/RESEARCH.md).

Each gene pays a fixed terminal cost. Let `r` be the remaining budget.
Among the `h` best-covered genes, one uses at most `floor(r/h)`
of that budget. Keeping one copy per species in each anchor bounds
the candidate clades. The score uses every copy. See the
[manuscript](docs/paper.pdf) and [proof map](docs/FORMALIZATION.md).

## Running the solver

Use `--incomplete` for induced-subtree scoring, including multicopy genes.
Each internal vertex has two children. A leaf is a species name. For example,
save this input as `genes.json`.

```json
{"genes": [[["a","b"],["a","c"]]], "budget": 1}
```

```sh
python3 checks/mdc_kernel.py genes.json --incomplete
```

The two separated copies of `a` force a terminal charge of one.
Every possible species cherry costs one more, so the example returns
`{"kind": "no"}`. Raising the budget to two gives score two and a tie
among all three species topologies. The solver returns a witness and
the number of optima on feasible instances. The optional integer
`anchors` selects the size of the anchor pool.

For complete, singly labelled genes, the strict-consensus algorithm
supports unrestricted optimization and a polynomial decision kernel
with at most `3k` taxa and `k` genes.

```sh
python3 checks/mdc_kernel.py checks/example.json
python3 checks/mdc_kernel.py checks/example.json --kernel
python3 -B checks/verify.py
```

[Scope](STATUS.md) · [Local checks](SUBMISSION.md) · [Source archive](submission.zip)
