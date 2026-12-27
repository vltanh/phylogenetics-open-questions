# Posterior-predictive column frequencies for 1STAR+LMW

The original input is a set of sequences and a width $L$. A feasible alignment chooses one contiguous, ungapped length-$L$ window per sequence. For each selected $r$-window seed, LMW(r) uses the observed letter frequencies in each seed column. It then chooses a window in each sequence by maximizing the sum of column log-odds against the background. The resulting alignments are compared by the original average information content computed on all selected windows. The 1STAR variant reduces the number of seed combinations evaluated. The last paragraph asks for another way to infer the column frequencies used by the window scan. [Akutsu, Arimura and Shimozono, §§2, 4–5, pp. 2 and 5–6](https://doi.org/10.1145/332306.332311).

## The published frequency estimate

Sjölander et al. derive predictive amino acid probabilities for alignment columns. [Sjölander et al. (1996)](https://doi.org/10.1093/bioinformatics/12.4.327). Use a Dirichlet mixture prior for the multinomial in a seed column. Let $c(a)$ count letter $a$ among the $r$ seed windows. For each component $h$ let $\alpha_h(a)>0$ be its parameters, $A_h=\sum_a\alpha_h(a)$ and $\omega_h>0$ its prior weight. Equations (8)–(9) of Altschul et al. give the one-letter predictive law and the posterior update. After all seed letters, the posterior component weight $\widetilde\omega_h$ is proportional to
$$
 \omega_h\frac{B(\alpha_h+c)}{B(\alpha_h)},
$$
where $B(\alpha)=\prod_a\Gamma(\alpha(a))/\Gamma(\sum_a\alpha(a))$. The proportionality constant makes the weights sum to one. The inferred frequency of a new letter is
$$
 \widehat f(a)=\sum_h \widetilde\omega_h
                  \frac{\alpha_h(a)+c(a)}{A_h+r}.
$$
Every term is positive, and summing over $a$ gives one. The predictive frequency therefore gives finite log-odds even for a letter missing from the seed column, when the background probability is positive. A mixture also allows seed evidence to move weight between different composition classes. [Altschul et al., Methods, “Multiple Alignment Log-Odd Scores” and “Dirichlet Mixtures,” Eqs. (4)–(9)](https://doi.org/10.1371/journal.pcbi.1000852).

## Use in the original window scan

For each seed in the original 1STAR shortlist, compute the estimates $\widehat f_j$ for $j=1,\ldots,L$ once. With the original background $p$, maximize
$$
 \sum_{j=1}^L \log\frac{\widehat f_j(t[j])}{p(t[j])}
$$
independently over the windows $t$ in each sequence. Evaluate the resulting full alignment with Akutsu et al.'s original average information content and keep the best candidate across the seed shortlist. For a fixed seed this scan optimizes its own additive window score exactly. Its estimated frequencies are calculated once per seed; the per-window scoring work is still linear in $L$. This gives the requested change at the frequency-estimation step with the original window constraints, seed generation and final objective. [Akutsu et al., LMW(r) and 1STAR+LMW(r), p. 5](https://doi.org/10.1145/332306.332311), [Altschul et al., Eqs. (6), (8) and (9)](https://doi.org/10.1371/journal.pcbi.1000852).

The seed scan uses a fixed predictive profile for all rows. The BILD objective integrates the shared column multinomial, so its predictive increments update after new observations. Altschul et al.'s implementation uses these predictive odds to resample one contiguous window at a time given the other windows. In the helix-turn-helix experiment, three widths were fixed in advance and each run searched for one segment per sequence. On these fixed-width configurations, the BILD sampler misaligned fewer sequences than the Wadsworth sampler in 48 cases and more in five. This comparison concerns the published Gibbs sampler and its BILD objective. The empirical ranking and approximation ratio of the seed-scan variant under the original information-content objective remain untested. The catalogue's **akutsu2000.2** result concerns hardness of optimizing an objective modified by fixed pseudocounts. [Altschul et al., Text S5, pp. 1–2](https://doi.org/10.1371/journal.pcbi.1000852.s005), [published Table S2](https://doi.org/10.1371/journal.pcbi.1000852.s007).
