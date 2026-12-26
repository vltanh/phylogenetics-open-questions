# CASTLES consistency under Taylor truncation

Use the unbalanced quartet of CASTLES Figure 1a with known species topology, focal length $t=T_1>0$ in coalescent units, and equal local substitution rates $\mu_1=\mu_2=\mu_3=\mu>0$. Write $L_I$ and $L'_I$ for the conditional means of the internal gene-tree branch length in substitution units given a matching or nonmatching unrooted topology. Equation (1) loses its term proportional to $\mu_2-\mu_3$, and Supplementary Eq. (S2) gives $L'_I=\mu$. Thus Eq. (6) is exact in this model. [CASTLES, Fig. 1a, Theorem 1 and §2.3.1](https://doi.org/10.1093/bioinformatics/btad221) [CASTLES supplement, Lemma S1, Eqs. (S1)–(S2)](https://www.ebi.ac.uk/europepmc/webservices/rest/PMC10311336/supplementaryFiles)

The exact ratio $d=(L_I-L'_I)/L'_I$ is

$$f(t)=\frac{3((t-1)e^t+1)}{3e^t-2}.$$

At fixed $t>0$, the right-hand side as a function of $u=e^t$ has derivative $-3(2t+1)/(3u-2)^2<0$ for $u>2/3$. The Taylor substitution $u=1+t$ goes below $e^t$ and increases the ratio to $r(t)=3t^2/(1+3t)$. The map $r$ is strictly increasing on $t>0$, so its inverse at $d=f(t)$ is strictly below $t$. Its inverse is the positive root in CASTLES Eq. (7). [CASTLES, §2.3.1, Eqs. (6)–(7)](https://doi.org/10.1093/bioinformatics/btad221)

With independent true gene trees there is positive probability of each topology class for finite $t>0$. The strong law applied to the topology indicators and their products with internal length gives convergence of both conditional sample means. The limiting CASTLES estimate in substitution units is $\mu r^{-1}(f(t))<\mu t$. The exact ratio has derivative

$$f'(t)=\frac{3e^t(3e^t-3-2t)}{(3e^t-2)^2}>0$$

for $t>0$ and increases from zero without bound. Its continuous inverse at the limiting ratio gives $t$, and the estimated nonmatching mean gives the conversion rate $\mu$.

CASTLES-Pro compares the Taylor rule to the exact Lambert inverse in Fig. S4 and tests their performance across gene-tree estimation errors in Fig. S5. Its sequence-length adjustment adds $1/s$ to both empirical means. The consistency argument here uses the unadjusted ratio, corresponding to $s=\infty$ in the paper’s true-gene-tree limit. [CASTLES-Pro, Eqs. (1)–(3) and Materials and Methods, p. 14](https://doi.org/10.1093/gbe/evaf200) [CASTLES-Pro supplement, Figs. S4–S5](https://www.ebi.ac.uk/europepmc/webservices/rest/PMC12648238/supplementaryFiles)
