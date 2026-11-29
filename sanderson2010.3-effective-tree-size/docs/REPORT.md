# Proof correspondence

Write a partition as a function from taxa to four colours that is surjective on the chosen subset. Choosing one representative per colour gives a four-element set. Steel and Sanderson's equivalence between this condition and tree identification is a published input. The Lean definition uses the partition property.

| Paper | Lean |
|---|---|
| Theorem 1, exact size and complete pair coverage | \`EffectiveSize.exact_value\` and \`full_pair_coverage\` |
| Theorem 1, local classification and maximizing subsets | \`large_decisive_iff\`, \`four_exact\` and \`all_largest\` |
| Theorem 2, edge decoding and solution recovery | \`read_edge\` and \`extract_ratio\` |
| Section 3, decision threshold | \`threshold\` |

The proof of \`contradiction_color\` chooses one taxon outside the nonedge and both repair anchors. Its colour and the two nonedge colours identify singleton blocks. The remaining taxa share the fourth colour. This is the same obstruction as the partition in the manuscript. The finite extraction guarantees do not depend on a complexity-class theorem. The manuscript applies Karp's and Zuckerman's results and includes the encoding analysis. Similarly, the manuscript derives coNP-hardness and the general \(\Sigma_2^P\) upper bound from fixed-set decisiveness and the quantifier structure.
