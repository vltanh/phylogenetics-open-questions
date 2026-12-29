# What changes between Buneman splits and ball clusters?

`buneman1971.1` · [Discussion, p. 394](https://homepages.inf.ed.ac.uk/opb/homepagefiles/phylogeny-scans/manuscripts.pdf#page=8) · [Question](../../../questions/buneman1971.1.json)

Buneman describes a limit where only one side of a split contributes. In the [draft](../../../answers/packages/buneman1971.1-sided-splits/docs/paper.pdf), a parameter changes the relative weights given to the two sides. The input distance remains symmetric. Positive splits are compatible throughout.

## Which inputs are unchanged?

| Parameter | Fixed dissimilarities |
| --- | --- |
| $t=0$ | Those satisfying the four-point inequality |
| $0<t<1$ | Ultrametrics with all positive distances equal |
| $t=1$ | All ultrametrics |

At intermediate settings labels at zero distance can be identified. The quotient must be equilateral. The result holds for the anchorwise and global strict-gap versions.

## A split visible only in the interior

For the strict metric in Proposition 5 the local rule picks a different internal split at each endpoint. The split separating labels $0,1$ from $2,3$ occurs exactly when $1/4<t<1/3$. Its score peaks at $t=2/7$. This example demonstrates a change in topology. It gives no general prescription for selecting a parameter on empirical data.

[Proofs and exact checks](../../../answers/packages/buneman1971.1-sided-splits/README.md) · [Source distinctions](../../../answers/packages/buneman1971.1-sided-splits/docs/sources.md)
