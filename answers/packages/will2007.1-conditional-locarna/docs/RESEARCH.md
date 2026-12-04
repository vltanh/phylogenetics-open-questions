# Research record for will2007.1

## Original question

Will et al. (2007), Discussion p. 0690, identify length dependence in LocARNA scores, including effects of the base-pair probability calculation, and ask for more precise treatment of length, GC content and other effects on pairwise alignment and clustering. The pipeline on p. 0682 uses an empirical upper quantile of the raw pair scores to form clipped dissimilarities and then runs WPGMA. The arc score and its accumulation are in Eqs. (2)–(3), pp. 0682–0683. The paper notes that different lengths may affect both levels. [Source](https://doi.org/10.1371/journal.pcbi.0030065)

The LocARNA 2.0 pairwise manual documents a length-calculated background by default. The pinned repository snapshot computes it as `1/(2n)` absent a user override and rounds the resulting weighted arc scores. The draft isolates the continuous scoring term in the original equation and records the additional input-ensemble and threshold effects. [Manual](https://s-will.github.io/LocARNA/md__build_Doc_man_locarna.html) · [Default function](https://github.com/s-will/LocARNA/blob/a6736722216bbb9541caf397f87742d5ff099d0b/src/LocARNA/aux.hh#L212-L220) · [Raw-score rounding](https://github.com/s-will/LocARNA/blob/a6736722216bbb9541caf397f87742d5ff099d0b/src/LocARNA/scoring.cc#L250-L261)

## Published overlap

Zhong, Andrews and Zhang (2014), §§2.1–2.4 and Fig. 3, use Altschul–Erickson same-length dinucleotide-preserving backgrounds. They fold each draw and align it to the original query. Their generalized extreme-value fit yields a separate tail distribution for each query. They accept edges where the larger of the two query tails is below an empirical cutoff, then extract and possibly merge cliques. The matched Rfam benchmark has 3,901 structures from 499 families. The reported peak F-measure changes from 64.8% for the original hierarchy to 74.9% for the clique workflow. The paper’s roughly 70% attribution to normalization refers to an edge-level comparison around false-positive rate 0.008. The original hierarchy is a separate baseline. The two one-query fits use surrogate–original comparisons and give no joint conditional calibration theorem. [Zhong et al.](https://doi.org/10.1504/IJBRA.2014.062996)

Müller et al. (2020), §§2.2 and 3.2, Fig. 2 and Supplementary Fig. S4, re-score dinucleotide-shuffled pairs, compare scores normalized by total sequence length and observe positive global score shifts as the structure weight increases. The shift persists in artificial 100-symbol pairs drawn with an average GC proportion of 50%. Their per-position penalty helps tune the extent of local alignments. This studies bias and the scoring objective on the pairwise level. [Müller et al.](https://doi.org/10.1093/bioinformatics/btaa431)

Will et al. (2013), LocARNAscan, Fig. 2 and the significance discussion, show that common fitted score families did not represent the tested semi-global scanning score histogram well and then fit its right tail. This is an empirical warning about choosing fitted tails. The comparison is to scanning, with a different score and search space. [LocARNAscan](https://doi.org/10.1186/1748-7188-8-14)

Exact uniform draws from symbol-count profiles are established by Jiang et al. The new construction uses whole score-matrix replay to retain dependence across overlapping comparisons. Repeating a clustering algorithm on null replicates also has general statistical precedents. For example, Kimes et al. use node tests under fitted Gaussian reference models. The manuscript works with discrete conditional profile laws, pooled ranks and a dependent sequence-score matrix. [Uniform type-class sampling](https://doi.org/10.1186/1471-2105-9-192) · [Statistical significance for hierarchical clustering](https://doi.org/10.1111/biom.12647)

## Repository and checks

No earlier answer relationship existed for this ID. The all-state PR snapshot and searches for the stable ID, LocARNA with GC, WPGMA or dinucleotide, and the locality paper title found no exact earlier outcome. The published methods and the draft have separate catalogue records.

The synthetic prototype checks 729 score perturbations around a clipped WPGMA dendrogram, 1,728 profile-conditioned batches for finite rank and replay behavior, independent-edge bias, and Holm graph certification with dependent tests. The prototype only enumerates small abstract word classes. Running LocARNA itself on biological data, empirical class recovery, and genome-scale performance are outside these checks. Lean and Comparator were deferred.
