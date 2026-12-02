# Credits and correspondence

István Miklós and Zoltán Toroczkai posed the question and derived the geometric insertion model. Theodore Harris and David Grey supplied classical branching explosion criteria; Azam Imomov gives the standard immigration formula. Joseph Abate and Ward Whitt give the discrete Fourier inversion and its alias error. [Source paper](https://doi.org/10.1007/3-540-44696-6_1) · [Conservativity](https://doi.org/10.2307/1427205) · [Immigration](https://www.mathnet.ru/eng/jsfu390) · [Fourier inversion](https://doi.org/10.1016/0167-6377(92)90050-D)

The-Anh Vu-Le directed the catalogue work. OpenAI Codex derived the simultaneous founder laws, explicit finite-rate certificate, exact checks and draft Lean. The branch kernels use singleton deletions. The related long-deletion work holds the geometric insertion law fixed. [Miklós, Lunter and Holmes](https://doi.org/10.1093/molbev/msh043) · [Catalogue PR #1033](https://github.com/vltanh/phylogenetics-open-questions/pull/1033)

The Lean files define the marked finite generators, keeping full diagonals when births exceed either cutoff. The limit over the length cutoff defines the minimal killed kernel. The exact PGFs are sums of these marked entries. Computable-coefficient error is expressed using a supplied numerical sample tolerance.

| Manuscript result | Draft Lean target |
| --- | --- |
| Equation (1), scalar backward flow | `scalarFlow` |
| Equation (2), the three founder laws | `markedFlow` |
| Equation (4), exact nonexplosion criterion | `conservativeIff` |
| Theorem 2, finite first moment suffices | `finiteMean` |
| Equation (5), existence and uniqueness of stationary length | `stationaryIff` |
| Equations (3) and (6), prefix error | `prefixCertificate` |
| Equation (7), coefficient enclosure | `coefficientCertificate` |

The direct clock interpretation, stationary PGF formula and adaptive numerical integration are justified in the paper. All seven Lean proofs are unfinished. Lean and Comparator compilation were deferred.
