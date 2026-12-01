# shekhar2018.1 · How many loci does NJst need near a short species branch?

For **every fixed number of species** $n\ge4$, NJst needs order $f^{-2}\log(1/\delta)$ independent, fully observed gene topologies in the worst case to recover the unrooted species topology with error at most $\delta$, for small $f$ and small $\delta$. Here $f$ is the shortest unrooted internal branch length in coalescent units. The estimate assumes the standard multispecies coalescent with one lineage per species and no input-tree error. The upper bound holds for every minimizing tie choice in ordinary neighbor joining.

[Research paper (PDF)](paper.pdf) · [LaTeX source](paper.tex)

## Finite bounds

Write $g=1-e^{-f}$. A sufficient sample size is

```text
2 (n−3)² log(n(n−1)/δ) / g².
```

A second sufficient bound replaces $2(n-3)^2$ by $64K^2$, where $K=16\max_x \sum_j\log(1+s_j(x))$ and $s_j(x)$ is the size of each sibling clade encountered on the ancestral path of taxon $x$. At species-tree height $O(\log n)$ the resulting requirement is $O(g^{-2}\log^4 n\,\log(n/\delta))$. A uniform $O(f^{-2}\log n)$ NJst guarantee for arbitrary shapes remains open.

With four taxa, NJst chooses a most frequent gene quartet. A two-point test shows that $m\ge\log(1/(4\delta))/(4f^2)$ for $0<f\le1/4$ and $0<\delta<1/4$. Grafting an arbitrarily long-stemmed clade onto one quartet leaf extends the minimax lower bound to each $n\ge4$.

## Prior work and scope

The [source question](https://arxiv.org/abs/1704.06831) concerns the branch-length exponent of NJst. [Kreidl](https://arxiv.org/abs/1108.5154) and [Allman, Degnan and Rhodes](https://arxiv.org/abs/1604.05364) proved population additivity. [Sun’s dissertation, Chapter 4](https://asset.library.wisc.edu/1711.dl/SUSQZLSY7YLI58W/R/file-41637.pdf) proves the full-gene-tree signed bridge gap for a different decoder, SEQUINED. Isolating each internal edge in the population metric transfers that estimate to an actual NJ stability radius. [Roch’s variance lower bound](https://arxiv.org/abs/1812.08357) applies to individual distances.

| Result | Lean declarations and assumptions |
| --- | --- |
| Edge lengths and quartet bridge | [BridgeSignal.lean](BridgeSignal.lean) proves the signed distance identities and finite bridge-length-bin cancellation. [NJst.lean](NJst.lean) identifies isolated edge weights. Population additivity and the existence of an isolating quartet with Sun’s contrast guarantee are explicit assumptions. |
| Range bound and complete NJ output | [GeneGraph.lean](GeneGraph.lean) proves the range on actual degree-one/three graph trees. [MeanTails.lean](MeanTails.lean) proves both tails and the pair union. `njst_failure_bound` in [NJst.lean](NJst.lean) bounds the probability that an actual complete NJ trace returns an incorrect split. The inputs have measurable distances, independence across loci for each pair, common means and the stated population facts. [Shifts.lean](Shifts.lean) proves the identical failure event for counts of internal vertices. |
| Depth-dependent bound | [DepthBudget.lean](DepthBudget.lean) proves the local Kingman incidence, log-count budget, exponential moments and finite product tails. [DepthNJ.lean](DepthNJ.lean) proves the pair moment from two marked path bounds and the actual NJ failure bound for a finite iid product, given the pair moment. The paper supplies the MSC waiting-time construction, identification of the conditional marked-path product, and the deterministic domination of a graph path by its two ancestral paths. |
| Sharp lower exponent | [QuartetVotes.lean](QuartetVotes.lean) proves the NJ Q/plurality equivalence, two-hypothesis affinity bound and explicit locus requirement under the quartet laws. [GraftedQuartet.lean](GraftedQuartet.lean) proves the Kingman waiting-time sum, common-nuisance affinity cancellation and the lower bound under arbitrarily close decorated quartet experiments. The biological graft and its Markov bound supply this last hypothesis in the paper. |

## Reproduce

The project pins Lean 4.35.0 and the public [ATLAS implementation of NJ](https://github.com/Deicyde/atlas-lean/tree/035e1808ca0c8983682b74153a02628d616d77ce). From this directory run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
python3 check.py
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

The checker exhausts the 3,275 integer quartet vote profiles with one through 25 genes. Independently it simulates 40,000 Kingman gene trees on rooted four-, seven- and eight-species examples, checks path lengths, and compares the NJ splits under the two distance conventions. These finite checks supplement the proofs.
