# Gene tree topology probabilities with variable population sizes

Degnan and Salter ask how the lineage-count factors $p_{uv}$ in their coalescent-history algorithm change if effective population size varies across branches or over time within a branch. Their output is the probability of an unranked gene tree topology for a fixed bifurcating species tree with one sampled lineage per species. The subsequent proposal to change which pair merges is a separate question. [Degnan and Salter (2005), equations (1), (2) and (12), and Discussion p. 35](https://www.asc.ohio-state.edu/kubatko.2/degnan_salter2005.pdf#page=12)

**Replacement for a finite branch.** For branch $b$ with time bounds $s_b\le t_b$ going backward, let $r_b(x)$ be the rate at which any specified pair merges. In diploid generations $r_b(x)=1/(2N_{e,b}(x))$. Use positive effective sizes with locally integrable reciprocal, and set

$$
\ell_b=\int_{s_b}^{t_b}r_b(x)\,dx.
$$

Griffiths and Tavaré write the variable-size death process as the unit-rate Kingman death process at this integrated time, and give the resulting finite-sample transition law explicitly. Setting their sample and ancestral counts to $u$ and $v$ yields $p_{uv}(\ell_b)$ for this branch, with $p_{uv}$ exactly the homogeneous kernel in Degnan and Salter's equation (1). For a constant size specific to a branch this gives $(t_b-s_b)/(2N_{e,b})$. Heled and Drummond's branch likelihood uses the same integral in its timed waiting and censoring factors, and their model permits branch-specific sizes. [Griffiths and Tavaré (1998), equations (2.1), (2.2) and (2.4)](https://www.columbia.edu/cu/simontavare/STpapers-pdf/GT98.pdf#page=7), [Heled and Drummond (2010), equations (2)–(4)](https://doi.org/10.1093/molbev/msp274)

**Why the same history sum works.** With $i$ lineages present, the total rate is $\binom{i}{2}r_b(x)$ and every pair has rate $r_b(x)$. Thus each merger mark is uniform among the $\binom{i}{2}$ candidate pairs, conditional on the jump times. A history fixes the entering and exiting counts on each branch. At those counts its allowed merger orders have the same conditional combinatorial weights as in the original algorithm. Substitute $p_{uv}(\ell_b)$ into equation (12) and sum over the same histories. If the clock above the root diverges, every remaining lineage coalesces almost surely and the original root count factor is one. [Griffiths and Tavaré (1998), assumption (A2) and §2](https://doi.org/10.1080/15326349808807471), [Degnan and Salter (2005), equation (12)](https://www.asc.ohio-state.edu/kubatko.2/degnan_salter2005.pdf#page=7)

For example, in the three-species tree $((A,B),C)$ the probability of a discordant topology is $e^{-\ell_{AB}}/3$ for each of the two alternatives. Here $\ell_{AB}$ is on the branch between the split of $A$ and $B$ and the root. Holding all branch integrals fixed gives the same unranked gene tree distribution even if the size trajectories differ within each branch. Timed gene genealogies can distinguish trajectories through their actual waiting times. [Heled and Drummond (2010), equations (2)–(4)](https://doi.org/10.1093/molbev/msp274)

The cited authors receive credit for the question, transition law, and species-tree likelihood. The-Anh Vu-Le directed the catalogue work, with source comparison and drafting by OpenAI Codex.
