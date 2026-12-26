# Selection, source audit, and remaining work

## Selection

Question `colbourn2007.2` is an untouched theoretical row in the Alignment optimization family at the inspected base `0960bcc7ac47dc7e28b8be676aaefecac5665507`. The repository and all-state PR search for `colbourn2007` returned no earlier package. Earlier alignment packages about edit normalization, trace greediness, median labels, parametric alignment, and projection bounds were excluded before this work.

The initial candidate `wang1994.1` asks for metric MAX-SNP hardness of star alignment. It was parked after the source audit: later metric NP-hardness results do not supply the requested approximation hardness, and a short rigorous reduction did not emerge. That important question remains open here. No metric-hardness result is claimed or repackaged as new.

## Primary sources read

- Colbourn, C. J. and Kumar, S. (2007), *Lower bounds on multiple sequence alignment using exact 3-way alignment*, BMC Bioinformatics 8:140. DOI: https://doi.org/10.1186/1471-2105-8-140 ; accessible full text: https://pmc.ncbi.nlm.nih.gov/articles/PMC1890300/ . The Conclusion asks for prediction from exact two-way alignment data. The weighted-selection discussion explicitly considers positional indel/substitution patterns. Therefore the present summary obstruction is partial, not a negative answer for every possible pairwise-data predictor.
- Sim, Jeong Seop and Park, Kunsoo (2003), *The consensus string problem for a metric is NP-complete*, Journal of Discrete Algorithms 1(1):111–117, DOI 10.1016/S1570-8667(03)00011-X; full text at https://www.sciencedirect.com/science/article/pii/S157086670300011X . This explicitly leaves metric MAX-SNP hardness open. It was used only to screen the parked Wang question, not as an ingredient of the present proof.
- Elias (2006), *Settling the Intractability of Multiple Alignment*, Journal of Computational Biology 13:1323–1339. https://doi.org/10.1089/cmb.2006.13.1323 . NP-hardness for every binary-or-larger metric does not settle metric APX/MAX-SNP hardness.

No exact prior publication of the two stated witness families or this rounding certificate was found in the targeted searches. That is not an exhaustive novelty certificate. The manuscript attributes the motivating prediction problem to Colbourn and Kumar and describes its precise scope.

## Established

1. Fixed binary words with identical pairwise distances and all optimal edit-count multisets at length four, but triple optima seven and eight.
2. Uniform stretches have exactly `(3t,2t,2t)` pairwise distances and exactly `7t` or `8t` triple costs.
3. Generic finite integer certificates on an arbitrary binary base grid prove lower bounds for every stretch. Boundary gluing is built into the rounded potential, and one permutation sorts the integral remainder vector both before and after each column.
4. Exact primal witnesses, independent integer checking, and explicit numerical/classification limits.

## Deliberately not claimed

- A full solution of `colbourn2007.2` using arbitrary positional pairwise data.
- Equality of edit-count profile multisets for every stretch; that statement is proved only at `t=1`.
- A distribution-free reason why every practical pairwise classifier must be no better than random.
- Completeness of the finite certificate system, new hardness of MSA, a universal faster triple-alignment algorithm, or biological accuracy guarantees.
- Lean kernel verification, external Palomar submission, or human review.

## Next useful direction

Use forced positional constraints in all optimal pairwise alignments to certify positive triple excess, and test whether such certificates guide the source authors' packing heuristic. This is separate work, with no claimed algorithm or theorem in this package.
