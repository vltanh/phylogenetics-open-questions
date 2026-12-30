# Compatible rooted-triplet compression with bounded taxon occurrences

Compatible q-MAXRTC has an NP-complete decision problem and an APX-complete optimization problem for every fixed q ≥ 2. Hardness persists with a height-two consistency witness and a taxon occurrence bound depending only on q. For q = 2 or 3 at most five occurrences per taxon suffice.

The output has exactly q internal vertices, including the root. The triplets form a set. The private-pair construction permits arbitrary outgroup choices within the opposite pair. Compatibility allows sparse inputs, so the complete triplet set of a binary tree remains a separate case.

For a graph on $n$ active vertices, give each vertex a private pair of leaves. Each edge contributes a triplet in each direction, using one private pair as the ingroup and a leaf of the opposite pair as the outgroup. At $q=2$ the optimum equals MAXCUT. At $q=k+1$ for $2 \le k \le n$, it equals twice the maximum $k$-cut. The extraction bounds apply even to output trees that separate pairs.

The [paper](docs/paper.pdf) answers [the compatibility question](https://doi.org/10.1016/j.ic.2023.105082) in Section 6 of Jansson, Mampentzidis and Sandhya. The [proof map](docs/FORMALIZATION.md) links the arguments to the [Lean sources](lean/CompatibleCuts/) and [Comparator](lean/palomar/CompatibleCuts/comparator.json). See [verification instructions](VERIFICATION.md) for the [child-path tests](checks/verify.py) and [palette and outgroup checks](checks/balanced.py).
