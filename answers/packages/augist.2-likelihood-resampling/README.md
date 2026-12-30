# Gene-topology likelihoods for AUGIST resampling

[Paper](docs/paper.pdf) · [Source audit](SOURCE_AUDIT.md) · [Formalization map](docs/FORMALIZATION.md) · [Verification](SUBMISSION.md)

Oliver's [AUGIST extension](https://doi.org/10.1093/bioinformatics/btn556) asks for a coalescent gene-tree likelihood in Mesquite. The search fits one species model to every gene tree in a fixed replicate block. It maximizes the product of rooted topology probabilities over the supplied panel, then shares one vote across distinct winning topologies. A panel entry specifies a tree and its coalescent lengths.

Use [finite.py](checks/finite.py) for exact replicate probabilities, strict majority clades and bounds under unknown dependence. Use the [Mesquite tree block filler](mesquite/augistlikelihood/AugistLikelihoodTrees/AugistLikelihoodTrees.java) to search on sampled blocks and obtain a stored block of weighted trees. The [tree score](mesquite/augistlikelihood/CoalescentBlockLikelihood/CoalescentBlockLikelihood.java) can be hired separately.

## Exact decisions and support

Run with Python 3.11 or later from the package root.

```sh
python3 -B checks/finite.py checks/example.json
python3 -B checks/finite.py checks/votes.json --topology AB
python3 -B checks/finite.py checks/coupled.json --clade A B
```

[Independent triplet draws](checks/votes.json) and [joint draws](checks/coupled.json) have the same locus marginals. The frequency of the AB cherry is `44/125` for independent draws and `3/5` for the joint table. With these marginals alone the attainable interval is `[1/10, 3/5]`. The strict majority cherry depends on the coupling.

* Each gene topology is a tip label or a nested pair of children. A label occurs at most once in a tree and maps to one population via `association`. Multiple alleles in one population and species missing from a locus are permitted. Root and resolve the gene trees before use.
* Each species model in `panel` has an `id` and a `tree`. Write a leaf as a species name or an object with a `tip` field. An internal vertex has a `children` pair. The optional `x` on a vertex describes its stem retention, the exponential of minus its length in coalescent units. Omitting `x` gives length zero. Omit the root stem. Use the same ID exactly for models of the same rooted topology. The candidates must have the same distinct species.
* Supply either `loci` with independent lists of weighted `gene` choices, or `joint` with a weighted list of whole `genes` blocks, one tree per locus. Keep shared posterior iterations aligned when dependence matters. Weights are nonnegative and normalized within each table. Exact decimal literals and quoted fractions such as `"2/5"` are supported.
* Each topology is profiled over its lengths **after** multiplying locus scores. The output `zero_likelihood` is the probability that every panel member has score zero. A failed block contributes no clades. The strict majority tree can be multifurcating. Frequencies are conditional on the input distributions and panel.
* `--topology ID`, `--clade A B` and `--zero` request bounds over all joint laws with the supplied marginals. For joint input, the bounds intentionally retain only its marginals. The optional calculation enumerates the full Cartesian product. Each endpoint includes an attaining law, an offset and a list of potentials per locus. Its one-based indices refer to positive-weight choices in input order. Marginals from a joint list combine repeated trees in order of first positive appearance.
* A certificate is checked by adding the offset to the selected potential at each locus and comparing the sum with the event weight on each block. The lower sum must be at most the event weight and the upper sum at least that weight. Both bounds must be attained by the reported laws with the prescribed marginals.

## Mesquite workflow

Use the [Mesquite 4.03 build 1133 Linux release](https://github.com/MesquiteProject/MesquiteCore/releases/tag/v4.03-build1133) and JDK 17. Set `MESQUITE_DIR` to the absolute path of a fresh, writable `Mesquite_Folder` in a separate installation. Compile into that installation before starting Mesquite. Use an unused file name for the NEXUS export.

```sh
test ! -e "$MESQUITE_DIR/mesquite/augistlikelihood" &&
  javac --release 17 -encoding UTF-8 -cp "$MESQUITE_DIR:$MESQUITE_DIR/jars/*" \
    -d "$MESQUITE_DIR" mesquite/augistlikelihood/*/*.java
python3 -B checks/finite.py checks/votes.json --export draws.nex --repetitions 100 --seed 28
```

1. Open the exported file in Mesquite as a fresh project. It contains the associated `SpeciesTaxa` and `GeneTaxa`, the candidate block and a gene-tree block for each sampled replicate. The exporter draws whole blocks from `joint` or samples each locus independently from `loci`, with replacement.
2. Under **Taxa&Trees**, choose **Make New Trees Block from** and **AUGIST likelihood winners (stored panel)**. Choose `SpeciesTaxa` for the new block. The filler takes the first stored species block as the candidate panel and every stored block on the associated gene taxa as a replicate. Use one association and keep unrelated blocks out of those inputs. Each species candidate needs explicit lengths and the complete species set.
3. Compute a rooted **Majority-Rule Consensus** from the winner block with **consider tree weights** enabled and limit `0.5`. The tree names record replicate, winning model index and number of tied topologies. A winning topology receives reciprocal tie weight even if several of its models maximize. Read clade support from this consensus. Its averaged lengths have no role in fitting the model.

For standalone evaluation, select **MSC topology log likelihood (gene tree block)** as a tree criterion. Choose the taxon association and **Stored Tree Blocks** for the gene source. Use **Select replicate block** between searches. The default length for an unassigned edge in this mode is 0.5 coalescent units. Partial species candidates use the induced gene trees on their represented species. The stored-panel search requires full candidates.

## Scope and precision

The absolute log-score tie window in Mesquite is `1e-10 + 32 * Math.ulp(peak)`. It is a numerical convention. With finite positive retentions every valid topology can survive to the ancestral population. Invalid or nonfinite scores stop the panel search. Check close comparisons and near-half support with the exact driver. NEXUS export requires finite branch lengths, at least two leaves per tree and case-distinct names within each taxon block using letters, digits, periods, underscores or hyphens and starting with a letter. The exact driver permits retention zero for an infinitely long branch.

The likelihood assumes neutral coalescence without migration and one genealogy per locus. Locus independence in the likelihood is distinct from independence in resampling. The calculation uses a finite panel with common parameters across loci. It does not fit continuously varying branch lengths or infer a Bayesian species posterior. The Mesquite workflow uses current module duties and requires no historical AUGIST binaries.
