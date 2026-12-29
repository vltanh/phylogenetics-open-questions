# Exact substitution channels for suppressing two-terminal regions in phylogenetic networks

**Claimed** for [brits2026.1](../../../questions/brits2026.1.json).

For JC, contracting a root-trapping region and suppressing the resulting degree-two vertex preserves the model. The effective edge for stochastic K2P and K3P ranges over exactly the entry-positive channels under the open Fourier bounds. A binary diamond excludes a quartet with internal eigenvalues (3/5, 1/5, 3/5), even allowing unit eigenvalues on nonidentity edges. Continuous-time K2P has a linear feasibility test for the rate boundary. A binary choice on every path can fill the strict K3P region. In open equivariant models with free invariant root laws, the two sinks of a root blob realize every positive invariant joint law with fixed inheritance weights.

## Scope

JC equality holds for every defined single-edge suppression, without a rooting or exterior separation hypothesis. Counting boundary vertices can leave a vertex of degree four where suppression is undefined. The paper treats ordinary suppression and the interpretation retaining boundary forks. The diamond refutes universal equality for K2P and K3P under either reading of the Fourier bounds.

Lean proves the switching tree, path and exterior response images, quartet exclusions, rate criteria and invariant joint-law constructions. The paper identifies network pruning with the response, handles root subdivision, graph simplification and the rate-generator dictionary, and interprets the two-sink factorization. The positive root law may vary within the invariant simplex.

Read the [paper](docs/paper.pdf), the [proof map](docs/FORMALIZATION.md) and the [replay instructions](VERIFICATION.md). The [source](docs/paper.tex) includes the boundary example and the exact lift formulas.
