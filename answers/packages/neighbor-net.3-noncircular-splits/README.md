# Split reconstruction beyond circular systems

Bryant and Moulton define circularity on pp. 256–257 by requiring one taxon order in which each split is a cut between cyclic intervals. On p. 264, following their archaeal chaperonin example, they ask for methods that return different representative collections of splits when Neighbor-Net's circularity constraint is too restrictive. Figure 12 compares Neighbor-Net with split decomposition on subsets, so split decomposition is already part of the original discussion. [Bryant and Moulton (2004), pp. 256–257 and Discussion, p. 264](https://doi.org/10.1093/molbev/msh018)

## Exact recovery from triplet and quartet weights

Quartet-Net takes weights on singleton–pair splits of triples and pair–pair splits of quartets. Under its exact-data hypothesis, the weight on each partial split is the sum of weights of the full splits displaying it. Equations (5)–(8) reconstruct full split weights from the triplet and quartet input by minima and subtractions. The algorithm extends partial splits one taxon at a time and prunes zero-weight candidates. Theorem 1 guarantees recovery with the correct weights when the input comes from a weighted 2-weakly compatible split system. The guarantee is for those induced weights. The implementation can also estimate weights by counting supporting alignment columns. [Yang, Grünewald and Wan (2013), equations (5)–(8) and Theorem 1, pp. 1214–1215](https://doi.org/10.1093/molbev/mst040)

## A noncircular output in the published benchmark

Figure 2 and Table 2 of the follow-up study report a seven-taxon simulated history with three reticulations. In the Quartet-Net column the following three splits were each recovered in all 100 runs. The right-hand column is their restriction to $\{a,b,c,d\}$, obtained by deleting the other three taxa from both sides. [Yang et al. (2014), Fig. 2 and Table 2](https://doi.org/10.1186/1752-0509-8-21)

| Full split | Restriction |
| --- | --- |
| $ab\mid cdefg$ | $ab\mid cd$ |
| $acefg\mid bd$ | $ac\mid bd$ |
| $adefg\mid bc$ | $ad\mid bc$ |

Any cyclic order on the full taxon set restricts to a cyclic order on the four retained taxa. For any such order, exactly two of the three pairings use adjacent pairs. The third groups the alternating positions. The three restrictions in the table therefore certify that the full splits cannot all occur in a circular system. The reported frequencies give an observed example. Arbitrary finite-sample alignment data fall outside the exact-data guarantee.

## Split networks with interior labels

FlatNJ is another published response to the circularity restriction. It uses weighted 4-splits, including singleton–triple as well as pair–pair patterns, and permits interior taxon labels. Its geometric model uses lines separating points arranged in the plane without requiring the points to lie on a circle. This allows a wider class of represented split systems while keeping drawings close to planar. These methods recover or display weighted splits. Reconstruction of the actual reticulation events is the separate question `neighbor-net.4`. [Balvočiūtė, Spillner and Moulton (2014), Methods, Figs. 1–3](https://doi.org/10.1093/sysbio/syu001)
