# Proof and verification scope

Section 4 of Goh, Fuchs and Zhang gives a uniform insertion proof for the Sackin mean on rooted binary labelled trees. Inserting on the stem counts once. Their conclusion asks whether the enumeration can be used for other indices. [Goh, Fuchs and Zhang, Sections 4 and 5](https://doi.org/10.1007/s00285-022-01831-2)

| Lean declaration | Scope |
|---|---|
| `number_of_insertions` | There is one insertion per vertex, including the root. |
| `one_step` | Summing over the entire insertion list gives the old score times the number of positions plus the transformed score. |
| `eigenmode_mean` | Any state satisfying the transfer eigenvector equation has the stated product growth factor. |
| `finite_mode_mean` | Exact averaging distributes over a finite list of such modes from every seed. |
| `power_means` | Explicit polynomial modes give the quadratic and quartic means from a one-leaf seed. |

The Lean tree keeps an order on its children to distinguish insertion positions. Symmetric scores agree on the unordered shape. A direct argument in the manuscript identifies the distinct-label growth process with uniform labelled trees when started at one leaf. The filtered degree argument in the manuscript gives the eigenbasis for every symmetric polynomial transfer space.

The checker evaluates the local transfer on nonpolynomial scores and compares projected means with direct enumerations from different seeds. It also reproduces the published quadratic first moment and the quartic coefficient table. [Bartoszek and colleagues, Theorem 5(a)](https://doi.org/10.1016/j.mbs.2020.108503)
