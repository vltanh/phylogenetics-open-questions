# Model and source correspondence

The [published article](https://doi.org/10.1007/s00026-026-00830-0) and [author preprint](https://arxiv.org/abs/2511.22736) give the motivating CFN analysis. The discussion in Section 6 asks about related DNA substitution models and incomplete lineage sorting. This paper addresses the substitution models.

## Statistical distinction

Algorithm 2 of Frohn et al. orders distance sums and compares their consecutive gaps. Equal gaps produce an incompatible collection of singleton profiles. With independent site inheritance the correlation of a pair is the weighted average of its displayed-path fidelities. Applying the logarithmic distance correction to this average generally differs from averaging corrected distances. The paper evaluates the exact decision at that limit. At the symmetric witness of Theorem 3 the source rule returns the singleton 03|12 with probability tending to one despite the true cyclic profile.

The pairwise collision of Theorem 8 gives distinct triangle and four-cycle profiles with matching pair distributions. Their fourth moments differ. Theorem 10 gives a different collision, with identical complete CFN site laws for differently labeled triangles. Attaching a common subtree produces arbitrarily large indistinguishable inputs. This is a nongeneric CFN obstruction. It rules out uniform consistency on the stated positive class. The argument applies when equal hybrid-edge kernels are composed into the outgoing edge.

The DNA result uses products involving distinct characters on the same sites. Each of the separate projections can lose the split, as the JC star example shows. The contrast identifies the displayed split without deciding which orientation generated a triangle. [Currie et al.](https://arxiv.org/abs/2606.26673) study triangle orientation under JC, which the reduced target suppresses. [Cummings et al.](https://arxiv.org/abs/2312.07450) provide background on CFN Fourier relations. The bibliography in the [paper](docs/paper.pdf) gives the references on binary recoding, CFN mixtures and concentration.

## Network reconstruction

The representative set is that of Definition 3.4 in Frohn et al., on the graph with parallel two-cycles suppressed. The span parameter counts original edges in switched paths. For each threshold the algorithm requires every included quartet to receive a unique profile. It uses R1 through R4 from Section 3, whose soundness is established by Proposition 3.1 and Lemmas 3.2 and 3.3. Theorem 3.9 supplies completeness once the representatives are present. Proposition 2.5 identifies the reduced graph. The paper gives a direct polynomial construction from a complete table.

The simultaneous sign bound covers dependent quartets and the adaptive choice of a prefix. The proof assumes independent sites and independent parental choices within a site. Linked genomic tracts, negative character fidelities, ambiguous states and incomplete lineage sorting require other arguments.
