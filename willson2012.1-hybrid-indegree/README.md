# Arc-length identifiability on normal networks of arbitrary degree

Question **`willson2012.1`** asks whether Willson's tree-average distance theorem extends beyond hybrid indegree two. This directory establishes the **specified-inheritance case for every indegree and every outdegree**, on the full class of normal networks in the paper's observation convention. Inheritance probabilities can be arbitrary positive specified values.

The graph, the root's distances and the inheritance probabilities are inputs. All incoming hybrid arcs have length zero. The theorem then identifies every remaining arc length, including zero lengths. It has no restriction on the number, degree, level or arrangement of reticulations.

The broader question of recovering unknown inheritance probabilities and lengths together remains open under general extensions of Willson's side-witness hypotheses. A second theorem gives the complete positive fibers of an arbitrary-parent star scaffold when the probabilities are unknown.

[Draft paper](docs/paper.pdf) · [LaTeX](docs/paper.tex) · [Main Lean theorem](lean/HybridIndegree/Displayed.lean) · [Inference implementation](infer_lengths.py)

## Main theorem

Let a finite rooted DAG have observation set `X`, containing its root. Assume that every unobserved vertex has a child of indegree one, every unobserved vertex of indegree one has at least two children, and distinct parents of a vertex are incomparable by ancestry. These are the tree-child, no hidden subdivision, and no-shortcut conditions.

At every nonroot vertex choose one parent independently with specified strictly positive probabilities. Every hybrid incoming edge has length zero. Then equal observed **tree-average distances imply equality of all arc lengths**.

The Lean statement `normal_network_tree_average_identifiable` is over the explicit finite average of randomly displayed trees. It does not assume an injective summary map, a successful reconstruction, a rank condition, or witness availability. Normal descendant witnesses are constructed from the graph conditions. The equality of the displayed-tree average and the covariance recurrence is proved separately.

| Issue | Result here |
|---|---|
| Specified equal inheritance, arbitrary hybrid indegree | All arc lengths identifiable |
| Specified unequal positive inheritance | Same theorem |
| Hybrid outdegree greater than one | Included |
| Zero normal arc lengths | Included |
| Unknown inheritance on the star scaffold | Exact complete positive fibers |
| Unknown inheritance on general normal networks | Not settled |
| Unknown rooted topology or unobserved root | Not covered |

## Reconstruction formula

From observed rooted distances form

`K(x,z) = (d(root,x) + d(root,z) - d(x,z))/2`.

For a hybrid `h`, select a normal descendant witness `y` of `h` and a normal descendant witness `x_q` of each parent `q`. For parent `p`,

`height(p) = [K(x_p,y) - sum_{q != p} alpha(h,q) K(x_p,x_q)] / alpha(h,p)`.

Ordinary branching vertices use the covariance of two normal-child witnesses. Hybrid heights are averages of their parent heights. Subtract heights along each normal edge. No displayed-tree enumeration is needed for reconstruction.

## Unknown inheritance: exact fiber

In the star scaffold, parent `i` has stem length `a_i`, pendant witness length `b_i`, and inheritance probability `alpha_i`; the hybrid has terminal length `c`. The data determine exactly

`R_i = a_i+b_i`, `S_i = alpha_i*a_i`, and `c`.

Every positive parameter choice with the same data is obtained from a probability vector `beta` by

`a'_i = S_i/beta_i`, `b'_i = R_i-S_i/beta_i`, `c'=c`,

with `beta_i > S_i/R_i` and `sum beta_i = 1`. This characterizes the whole fiber for every finite parent set.

## Implementation

```sh
python infer_lengths.py checks/example.json
python checks/verify.py
```

The input supplies topologically ordered parent sets, positive rational probabilities, observed vertices including `0`, and their distance matrix. The program validates the graph assumptions and returns incoming normal weights, exact residu