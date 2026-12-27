# Minimizing network level for full rooted triplet profiles

**Claimed. AI reviewed and Lean verified.** The [question](../../../questions/to2009.2.json) asks for the minimum level among binary networks displaying every demanded rooted triplet, given the promise that some network displays exactly that profile.

Finding this minimum is **NP-hard**, even on full profiles with no proper nonsingleton SN-set. The [paper](docs/paper.pdf) gives a polynomial reduction from Vertex Cover. The [Lean reduction](lean/ReflectiveLevel/Reduction.lean) proves that its table is reflective and SN-trivial, computes its size and proves the equivalence at the specified level cap. The complexity conclusion uses the classical hardness of Vertex Cover and the polynomial implementation in the [TeX source](docs/paper.tex).

The [treerank conjecture](../../../questions/to2009.3.json) holds for extremely dense inputs. At a chain length independent of the cover bound, the optimum encodes the minimum cover size. An L-reduction from cubic Vertex Cover gives **APX-hardness**. A polynomially recognizable family admits a $95/92$ approximation from the triplet rows alone. The [rounding proofs](lean/ReflectiveLevel/Rounding.lean) cover the error bound, access tests and ratio calculation. The paper proves the recognition algorithm, the component estimates and the complexity consequences.

There is an exact algorithm with running time $2^{O((k+1)^4\log(k+2))}\operatorname{poly}(|X|)$ for optimum containing level $k$. The canonical SN hierarchy splits the instance into local total-reticulation problems. Long runs of labels that agree on their outside triplets can be shortened and later restored without spending reticulations. Each remaining search uses a number of labels bounded in terms of $k$.

Containment and exact reflection agree through level one. A profile on five taxa has minimum containing level two and minimum reflecting level three. The gap persists after tree substitution, hence at every size at least five.

## Verification and scope

The [Lean project](lean/README.md) uses directed subdivisions and biconnected vertex sets. The [proof map](docs/FORMALIZATION.md) explains the statements and the [dependency record](docs/route_differences.tsv) identifies the more general lemmas used in the graph proofs. The [source audit](docs/SOURCE_AUDIT.md) distinguishes the objective and input promise from the dense and exact-reflection problems in the literature.

Run the graph checks with Python 3.10 or later and assertions enabled.

```sh
python3 -B checks/approximate.py
python3 -B checks/reduction.py --exhaustive
python3 -B checks/verify.py --exhaustive
```

The [reduction](checks/reduction.py) constructs the table, reflector and cover witnesses and checks the charge extraction. The [solver](checks/solve.py) exposes `solve_reflective` for promised inputs and `solve` for dense tables with uniform SN quotients. The [verification guide](docs/VERIFICATION.md) covers the example commands, Lean audit, [Comparator](lean/palomar/ReflectiveLevel/comparator.json), [metadata](lean/palomar/ReflectiveLevel/formalization.yaml) and [source archive](submission/palomar-source.tar.gz).

See the [credits](docs/CREDITS.md) and [license](lean/LICENSE).
