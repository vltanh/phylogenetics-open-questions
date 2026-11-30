# Verification and dependencies

The original problem appears in Section 11 of the 2004 article. The 2005
technical report supplies a polynomial existence test and global optimum on
feasible inputs. Theorem 2.2 gives an observed optimal root, and the text
following it already states the slower observed-root scan and its bound.
Theorem 2.4 gives the optimum via connected components of the root-independent
four-gamete incompatibility graph. Theorem 3.6 proves the faster construction.
[Original article](https://doi.org/10.1142/S0219720004000521) · [Resolution](https://doi.org/10.1016/j.jcss.2004.12.009) · [Technical report](https://csiflabs.cs.ucdavis.edu/~gusfield/unrootedform.pdf)

| Note result | Lean target | Scope |
| --- | --- | --- |
| Two-way minimization | `chooseBest_spec` | Combines exact optima over two predicates. |
| Finite scan | `scan_spec` | Assumes that the fixed-root solver satisfies its optimum specification. |
| Global transfer | `root_unknown_global` | Also assumes that listed roots cover all galled-tree costs and that a feasible galled-tree achieves a global optimum. |

The last theorem's hypotheses are the finite interface to the published
network results. The root-relative conflict graph and root-independent
four-gamete graph are distinct. Complexity statements in the note are
mathematical arguments. The raw-matrix linear-time consistency question
`gusfield2004-fine.1` is separate.

Lean `v4.37.0-rc1` and the locked Mathlib revision
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8` built all source and Palomar modules.
The target audit allowed only `propext`, `Quot.sound` and `Classical.choice`.
It observed no axiom dependencies for `chooseBest_spec` and only
`propext` and `Quot.sound` for the other two targets. The standalone Challenge
contains three intentional placeholders.

An independent finite sanity check enumerated 204,816 instances of the
abstract optimization interface meeting its hypotheses, with four candidates,
costs in `{0,1,2}`, and all root lists of length up to three.
It reproduced the optimum in every feasible instance and returned an empty
option in every infeasible instance.

Lake Comparator accepted all three targets with its default Lean kernel. The
local run used a temporary configuration with NanoDa disabled because
`nanoda_bin` was unavailable. The distributed configuration enables NanoDa.
From `lean/`, reproduce the default-kernel check as follows.

```sh
local_config=$(mktemp)
jq '.enable_nanoda = false' palomar/RootUnknown/comparator.json > "$local_config"
lake comparator --config="$local_config"
rm "$local_config"
```
