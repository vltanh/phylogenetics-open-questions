# Quintet concordance-factor ideals and exact root tests on a five-cycle

The [manuscript](docs/paper.pdf) gives full affine vanishing ideals for the five-cycle cases marked incomplete in Cummings et al. Table 4. This is a partial answer to [cummings2026.3](../../../questions/cummings2026.3.json). The model fixes the cyclic order ABCDE with the hybrid ancestral to A. It uses independent inheritance and one sampled lineage per taxon. More general network ideals, including incomplete four-cycle cases, remain open here.

The pendant root at B and the cycle roots AB and BC share a polynomial graph. In common coordinates their irreducible equations F, G and H give the union equation FGH. A polynomial syzygy relates these equations, and their pairwise intersections coincide in the real chart specified in the paper. On exact probabilities with positive finite edge lengths and interior inheritance probabilities, the signs of the equations and the affine and graph constraints distinguish each root from every rival. Reflection treats E, EA and DE.

See the [TeX](docs/paper.tex), [research record](docs/RESEARCH.md), [proof map](docs/FORMALIZATION.md), [Lean guide](lean/README.md) and [bundle information](SUBMISSION.md).

## Exact generators

With `src` on the Python import path, [ideals.py](src/ideals.py) returns expressions in the Table 1 observation variables `u_1` through `u_15`. The archive indices are 0 for B, 4 for AB, 5 for BC, 3 for E, 8 for EA and 7 for DE.

```python
from ideals import full_generators, root_diagnostic, union_generators

pendant_ideal = full_generators(0)
adjacent_union = union_generators()
reflected_union = union_generators(reflected=True)
pendant_test = root_diagnostic(0)
```

The diagnostic is a sum of squares. Its zero set selects the specified root conditional on the labeled open model. It does not test whether an arbitrary probability vector belongs to the stochastic family.

## Verification

Install the dependencies in [requirements.txt](checks/requirements.txt), then run these commands from the package directory.

```sh
python3 -B checks/verify.py
python3 -B checks/sync_palomar.py
cd lean
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
python3 -B ../checks/comparator.py
```

The tests compare the archived maps to independent merger calculations, the Appendix and Lean formulas to the polynomial substitutions, and the ideal and sign expressions to exact interior and boundary examples. The [proof map](docs/FORMALIZATION.md) specifies which arguments are formalized.
