# Model and related enumeration results

The [author manuscript of Gambette, Berry and Paul](https://monge.univ-eiffel.fr/~gambette/2009GambetteBerryPaulGenerators.pdf) gives the model in Definition 2.1, bounds in Section 2.3 and a generator construction algorithm in Section 2.4. The [published paper](https://doi.org/10.1007/978-3-642-02441-2_26) places the bounds on page 294. The observation about loose bounds motivates `gambette2009.1`.

* Directed acyclic multigraphs have a root of degree pair $(0,2)$, splits $(1,2)$, hybrid sinks $(2,0)$, continuing hybrids $(2,1)$ and ordinary leaves $(1,0)$. A generator is biconnected with exactly $k$ hybrids. Deletion connectivity excludes ordinary leaves and permits the double arc at level one.
* Isomorphism forgets every vertex label. The numerical root label varies. Outgoing slot order serves only in the upper bound. The signed count uses vertex permutations, with no extra permutations of parallel arcs.
* Section 2.3 gives $2^{k-1}\le g_k<(k!)^2 50^k$. [Gambette's generator software](https://monge.univ-eiffel.fr/~gambette/ProgGenerators.php) reports $1,4,65,1993,91454$ through level five.

## Counting precedents

| Source | Relation to the problem |
| --- | --- |
| [Billey, Konvalinka and Matsen (2017)](https://arxiv.org/abs/1507.04976) | Tanglegrams use matched binary trees and symmetry quotients. The restricted caterpillar construction gives an explicit map to biconnected generators with a bounded fibre. |
| [McDiarmid, Semple and Welsh (2015)](https://doi.org/10.1007/s00026-015-0260-2) | Theorem 1.1 studies vertex-labelled networks as the number of vertices grows. Their sink and parallel arc conventions differ. |
| [Bouvel, Gambette and Mansouri (2020)](https://arxiv.org/abs/1909.10460) and [Stufler (2022)](https://arxiv.org/abs/2102.10329) | Their leaf parameter grows at fixed level. Stufler uses a finite family of generators in Section 3. |
| [Gunawan, Rathin and Zhang (2020)](https://arxiv.org/abs/1812.08569) and [Fuchs, Yu and Zhang (2022)](https://web.math.nccu.edu.tw/mfuchs/enum-galled-networks-rev.pdf) | One-component galled networks have labelled leaves. Passing to this generator count requires controlling biconnectivity, possible continuing hybrids and the symmetry quotient. |
| [Yu and Zhang (2026)](https://arxiv.org/abs/2605.23126) | The asymptotics concern binary networks on a growing set of taxa with a restricted reticulation parameter. The generator model has no ordinary leaves. |

These comparisons concern the objects counted. Other counting arguments may admit translations. The paper makes no priority claim.
