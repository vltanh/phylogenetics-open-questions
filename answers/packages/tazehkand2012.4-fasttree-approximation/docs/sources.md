# FastTree and maximum rooted triplet consistency

The [preprint](https://arxiv.org/abs/1205.3532) poses the approximation problem in Section 5, item 4. [Algorithms 6, 396–406](https://doi.org/10.3390/a6030396) gives the published heuristic on page 400 and discusses reflective input using unrefined closeness.

The refined rule increments the close pair of each triplet and decrements both cross pairs. A static decreasing sort precedes the union operations. Algorithm 1 leaves tie breaking unspecified. The analysis takes the list to contain all pairs, including those untouched by the input. The general guarantee concerns the worst legal order. The compatible obstruction holds for every order.

Section 2 uses a species set and allows multiple resolutions on a three-element set. The paper treats the input leaf union and a separately declared species set. The likelihood program FastTree by Price and collaborators solves a different problem.
