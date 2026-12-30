# A reference measure for unrooted coalescent branch lengths

**Claimed** for [degnan2013.1](../../../questions/degnan2013.1.json).
[Manuscript](docs/paper.pdf) · [Proof map](docs/FORMALIZATION.md) · [Source archive](submission/degnan2013.1-unrooted-metric-density-palomar.zip)

With exact branch lengths and known positive rates shared by lineages
within each population interval, the gene tree law is singular in the
ordinary edge coordinates for `n ≥ 3` sampled lineages. Use normalized
Hausdorff measure on the union of feasible charts of dimension `n − 1`.
For each rooted history divide its event density by

`2 sqrt(D(L) D(R)) ∏ᵥ rᵥ`.

Here `L` and `R` are the root subtrees, and `rᵥ` is the local mutation
rate at merger `v`. The messages satisfy

```text
D(leaf) = E(leaf) = 1
D((L,R)) = D(L) E(R) + E(L) D(R)
E((L,R)) = D((L,R)) + E(L) E(R).
```

On a finite dated network, weight each legal history by its inheritance
probability. The same observed metric may have several explanations.
Add their density contributions at that metric. The model conditions on
population parameters. Estimated branch lengths and stochastic
lineage-specific rates require a separate observation model.

## Calculation

[Tree calibration](checks/density.py) uses rational times and rates,
contemporary tips and a binary species tree. [Network histories](checks/histories.py)
evaluates supplied cells. Its caller specifies the routes through their
edge constants, event rates, inheritance probabilities, legal intervals
and integrated hazards. The [hybrid trio](checks/network_test.py) illustrates
both overlapping support and an excluded parental route.

## Local verification

Use the pinned Lean toolchain with Comparator on the executable search
path. Python checks require SymPy and PyYAML. Run from the package root.

```sh
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 -B checks/comparator.py
python3 -B checks/verify.py
python3 -B checks/network_test.py
python3 -B checks/check_package.py
sha256sum -c submission/SHA256SUMS
```

Lean verifies the coordinate inverses, energy decomposition, actual rectangular edge matrix and its Gram determinant, rate scaling, edge offsets, and addition of chart densities on possibly overlapping images. Identifying each chart reference with Hausdorff measure uses the area formula. The rooted coalescent law, route interpretation, legal cell enumeration and implementation are external.

Rebuild the deterministic bundle with `python3 -B checks/package_submission.py`.
From the package root verify its checksum with
`(cd submission && sha256sum -c *.zip.sha256)`.
