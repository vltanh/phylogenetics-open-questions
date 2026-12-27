# Rate variation and misleading quartets

[Question](../../../questions/chang1996-inconsistency.1.json) · [Mixture risk](../chang1996-inconsistency.1-mixture-risk/README.md) · [Manuscript](../chang1996-inconsistency.1-mixture-risk/docs/paper.pdf)

## One rate per site

[Chang](https://doi.org/10.1016/0025-5564(95)00172-7) studies convergence of the estimated topology. The quartet minimum in (4.6) and the least squares projection in Section 4 agree under the strict conditions of Proposition 4.2. In Section 5, Proposition 5.2 compares pure likelihoods at a limiting distribution. Theorem 5.3 gives an almost surely wrong eventual topology for a constructed binary quartet for each prescribed invariant fraction in $(0,1)$, with sufficiently short positive internal length. Section 6, p. 212, allows a small positive scalar rate for the slow class. The construction is an existence result.

[Susko, Inagaki and Roger](https://doi.org/10.1093/molbev/msh159) give an exact comparison in Table 1 and equations (1) to (4). For $AC|BD$ with pendant lengths $b$ at $A,B$ and length $a$ elsewhere, a common strictly increasing distance transform $g$ gives the comparison
$$
 h=g(2b+a)-2g(a+b)+g(3a).
$$
The source wins when $h>0$, $AB|CD$ wins when $h<0$ and they tie at zero. Strict concavity gives strict decrease in $b>0$. Table 2 and Figure 2 illustrate selected rate laws. A limiting tie alone does not specify the sample decision.

[McTavish, Steel and Holder](https://doi.org/10.1016/j.ympev.2015.07.027), Appendix A, Theorem 1 and Lemmas 3 to 6, treat analytic distance distortion under their derivative and monotonicity hypotheses. In the stationary Jukes–Cantor application a finite mixture gives mismatch probability $3(1-\mathbb E e^{-4Rt/3})/4$. The assumed and generating mismatch functions are analytic and vanish at zero with positive derivatives when some positive rate has positive weight. Homogeneous inversion gives $g(t)=-(3/4)\log\mathbb E e^{-4Rt/3}$. Differentiating gives the exponentially tilted mean rate and then $-4/3$ times the tilted variance. Thus any nonconstant such mixture gives strict concavity and admits a positive-length quartet with a unique wrong choice. Strict inequalities persist locally by continuity.

## Complementary assignments on branches

[Štefankovič and Vigoda](https://doi.org/10.1080/10635150701245388), Figure 2, supplementary Theorems 1 and 2 and Remark 4, mix complementary pairs of pendant probabilities $C+x,C-x$ equally on a fixed topology, with common internal probability $\alpha$. For fixed $0<C<1/4$ under Jukes–Cantor or $0<C<1/2$ under CFN and sufficiently small admissible $x>0$, a wrong topology uniquely maximizes profiled expected homogeneous likelihood for $0<\alpha<\alpha_c(C,x)$. It ties the source at the positive critical value. The paper leaves the general region above that point unclassified. Remark 4 distinguishes a particular equality in CFN from locating the first transition.

Their [Theorem 30](https://doi.org/10.1089/cmb.2006.0126) compares an equal mixture of complementary Jukes–Cantor pendant assignments $1/8\pm x$ with internal probability $x^2$ for small positive $x$. The wrong Jukes–Cantor fit beats even the Kimura three-parameter fits on the other topologies. The nested homogeneous families therefore give the same wrong split for either Kimura fit. Theorem 32 concerns the separate mixing problem for nearest-neighbor interchange on five taxa under the specified prior and sampling assumptions.

[Matsen and Steel](https://doi.org/10.1080/10635150701627304), discussion and Appendix 2, Lemma 8, use continuity of the minimum Kullback–Leibler divergence on the interior of the pattern simplex. A strict likelihood gap persists on an open neighborhood of positive edge probabilities and mixture weights with topology fixed. A frequency over parameters requires a measure on that space.

## Proof scope

The [formalization](../chang1996-inconsistency.1-mixture-risk/README.md#proof-map) gives an independent scalar rate argument including the binary case, an exchange inequality for the finite scalar distance transform, the quartet sign test, a direct gap bound and the model inclusion implication. The published numerical plots, full analytic transformation theorem, complementary mixture phase transitions and Markov chain bounds are source results.
