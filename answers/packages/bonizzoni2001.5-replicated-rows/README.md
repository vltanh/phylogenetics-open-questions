# A uniform sub-two approximation when a word has positive sample frequency

**Question `bonizzoni2001.5`.** This gives a constant strictly below two on families with one word of frequency bounded below, even with unboundedly many distinct words and arbitrary lengths. The guarantee tends to two on diffuse families.

The target in §5 is a fixed constant independent of the number of rows. Center-star gives 2−2/k and the Bafna–Lawler–Pevzner fixed-subset algorithm gives 2−l/k, which both approach two for fixed l and growing k. The following instance bound can be used alongside either guarantee. [Original, §5 and duplicate-row Lemma 3](https://doi.org/10.1016/S0304-3975(99)00324-2) · [Bafna, Lawler and Pevzner](https://doi.org/10.1016/S0304-3975(97)00023-6) · [Earlier star-refinement package](https://github.com/vltanh/phylogenetics-open-questions/pull/574)

Normalize costs by the square of the row count. For distinct word types i,j let dᵢⱼ be their minimum pair alignment cost. The fixed metric on letters and the gap makes d a metric on words by merging two alignments at their common word and applying the column triangle inequality. Write W=Σᵢ<ⱼ pᵢpⱼdᵢⱼ, a lower bound on the normalized optimum. For each candidate center c, merge optimal spokes, using one aligned copy for each type, then expand all duplicate rows identically. Within-type pairs cost zero. A cross-type pair costs at most dᵢc+dⱼc. Thus candidate c costs at most Σᵢ pᵢ(1−pᵢ)dᵢc. Averaging over centers with probabilities p_c gives the upper bound

$$2W-\sum_i p_i^2\sum_j p_j d_{ij}.$$

For each i, averaging the triangle bound dⱼₕ≤dⱼᵢ+dᵢₕ over unordered pairs gives W≤Σⱼpⱼ(1−pⱼ)dᵢⱼ≤Σⱼpⱼdᵢⱼ. Substitution yields the announced factor. The zero-cost case has identical inputs and is exact. The implementation needs only polynomially many ordinary two-row alignments and star merges. Multiplicities here are observed numbers of rows in the ordinary input. No freely chosen pair weights enter the proof.

**Attribution.** Gusfield and Bafna, Lawler and Pevzner developed metric star and subset approximations. Codex derived the frequency-sensitive bound using the published star and duplicate-row constructions. OpenAI Codex compared the original pages, the cited results and the catalogue for the Formal Phylogenetics project. The search included titles and descriptions of open and closed PRs through #729. Independent assessment is pending.
