# Source audit for augist.2

## The requested likelihood

[Oliver (2008)](https://doi.org/10.1093/bioinformatics/btn556), Sections 2.1, 2.2 and 3, pp. 2932–2933, describes repeated searches on a newly sampled gene tree per locus followed by consensus. The extension names ESP-COAL as an example of the coalescent criterion unavailable in Mesquite at publication. The [author's instructions](https://www.lycaenid.org/augist/AUGISTinstructions.pdf), steps 2.1–2.15 and the consensus instructions, specify associated taxon blocks, criterion selection, a single random tree per locus and optional reciprocal tie weights. The [historical download](https://www.lycaenid.org/augist/) targets the Mesquite 2.x package system. The supplied implementation uses the tree duties of Mesquite 4.03 directly.

[Carstens and Knowles (2007)](https://doi.org/10.1080/10635150701405560), p. 403, compute the product of COAL probabilities of the locus trees at a specified species model. [Degnan and Salter (2005)](https://doi.org/10.1111/j.0014-3820.2005.tb00891.x), pp. 25–29, use lineage transitions and coalescent histories to obtain topology probabilities. [Wu (2012)](https://doi.org/10.1111/j.1558-5646.2011.01476.x) develops the ancestral configurations used by STELLS. A configuration identifies the gene lineages present at a population boundary, permitting repeated samples per species. The panel driver and Mesquite scorer implement this style of dynamic program. [Wu (2016)](https://doi.org/10.1093/bioinformatics/btw261) describes the separate CompactCH approach.

## Procedural precedent

[Harris, Carling and Lovette (2014)](https://doi.org/10.1111/evo.12280), p. 505, “Bootstrapping STEM and STELLS”, form 100 replicates by drawing one posterior genealogy per locus from a *BEAST analysis. They fit likelihood species trees and use a majority consensus. Their [STEM](https://doi.org/10.1093/bioinformatics/btp079) inputs include times for clock-like trees. STELLS uses topologies. The account leaves the alignment of posterior iterations across loci unspecified. This is a precedent for the resampling and likelihood combination using external programs. It does not provide the Mesquite criterion.

[Liu and Pearl (2007)](https://doi.org/10.1080/10635150701429982) discuss reweighting gene-tree distributions in Bayesian inference. [Heled and Drummond (2010)](https://doi.org/10.1093/molbev/msp274) jointly model species trees and genealogies. The optimization frequency studied here has a different interpretation from a posterior.

## Mesquite interfaces

The [release](https://github.com/MesquiteProject/MesquiteCore/releases/tag/v4.03-build1133) corresponds to source commit `4a01994d5ee21ea48414d3cc42e3265f66c17372`.

* [DeepCoalMultLoci](https://github.com/MesquiteProject/MesquiteCore/blob/4a01994d5ee21ea48414d3cc42e3265f66c17372/Source/mesquite/coalesce/DeepCoalMultLoci/DeepCoalMultLoci.java) uses a species-tree criterion, association source and contained tree block source. [AddAndRearrange](https://github.com/MesquiteProject/MesquiteCore/blob/4a01994d5ee21ea48414d3cc42e3265f66c17372/Source/mesquite/search/AddAndRearrange/AddAndRearrange.java) consults the score direction and delegates the replicate index to an incrementable scorer.
* [StoredTreeBlocks](https://github.com/MesquiteProject/MesquiteCore/blob/4a01994d5ee21ea48414d3cc42e3265f66c17372/Source/mesquite/trees/StoredTreeBlocks/StoredTreeBlocks.java) selects a stored block by taxon block and index. Its current-block selection can default to the first choice. The likelihood scorer checks the finite index bounds before fetching a replicate.
* [ManageTrees](https://github.com/MesquiteProject/MesquiteCore/blob/4a01994d5ee21ea48414d3cc42e3265f66c17372/Source/mesquite/trees/ManageTrees/ManageTrees.java) hires the block filler and stores its output. [Attachable](https://github.com/MesquiteProject/MesquiteCore/blob/4a01994d5ee21ea48414d3cc42e3265f66c17372/Source/mesquite/lib/Attachable.java) serializes a named double attachment via its string form. The filler writes round-trippable binary64 shares.
* [MajRuleTree](https://github.com/MesquiteProject/MesquiteCore/blob/4a01994d5ee21ea48414d3cc42e3265f66c17372/Source/mesquite/consensus/MajRuleTree/MajRuleTree.java) reads the `Weight` attachment. [BipartitionVector](https://github.com/MesquiteProject/MesquiteCore/blob/4a01994d5ee21ea48414d3cc42e3265f66c17372/Source/mesquite/consensus/lib/BipartitionVector.java) applies a strict comparison at the half-frequency limit.

The [release checks](checks/VERIFICATION.md) use synthetic inputs. The question concerns the criterion inside the resampling workflow. Historical binary compatibility and unconstrained optimization of continuous lengths are outside that scope.
