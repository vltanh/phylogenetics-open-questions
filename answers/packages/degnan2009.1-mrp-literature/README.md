# Asymptotic matrix representation with parsimony under the multispecies coalescent

Degnan, DeGiorgio, Bryant and Rosenberg asked whether methods such as matrix representation with parsimony (MRP) can be used in the same asymptotic consensus setting as their majority, greedy and rooted-triple methods. The input is independent, known rooted gene trees from a common bifurcating species tree under the multispecies coalescent (MSC), with one sampled gene lineage per species. The question concerns increasing the number of loci. [Original paper, Asymptotic Consensus Trees, p. 38 in the journal pagination](https://doi.org/10.1093/sysbio/syp008)

Yuancheng Wang and James H. Degnan, *Performance of Matrix Representation with Parsimony for Inferring Species from Gene Trees*, Statistical Applications in Genetics and Molecular Biology 10(1), Article 21 (2011), give a direct answer. Ordinary MRP is statistically inconsistent under the MSC, and rooted-triplet MRP is statistically consistent. Wang's public thesis exposes the analytical calculation behind the ordinary MRP result in §§4.1–4.2, pp. 71–79, specifically equations (4.1), (4.2) and (4.5). [Journal article and abstract](https://doi.org/10.2202/1544-6115.1611) and [thesis](https://ir.canterbury.ac.nz/server/api/core/bitstreams/2e93f0fb-082c-42d8-93c9-4e3798346618/content#page=1)

## Ordinary MRP on complete gene trees

Each nontrivial clade in a source gene tree gives a binary parsimony character. Species in the clade carry 1, other species carry 0, and the all-zero reference outgroup distinguishes the rooting. Wang's consensus case $w=0$ means no taxa are pruned. His expected parsimony score (EPS) averages the full single-gene score over the MSC gene-tree distribution. The strong law applies to each candidate tree's score and hence to the difference of two candidates' scores. [Thesis §2.3 and §4.1](https://ir.canterbury.ac.nz/server/api/core/bitstreams/2e93f0fb-082c-42d8-93c9-4e3798346618/content#page=1)

For the true rooted species tree $T=(((A,B),C),D)$, compare $U=((A,B),(C,D))$. In the thesis equations (4.1) and (4.2), set $w=0$ and $X=e^{-x}$ and $Y=e^{-y}$ for the two internal branch lengths in coalescent units. Subtracting these two published expressions gives
$$
 \operatorname{EPS}(T)-\operatorname{EPS}(U)
 = -1+Y+\tfrac16 XY-\tfrac19 XY^3 .
$$
At $X=Y=99/100$ this difference is $4{,}661{,}711/100{,}000{,}000>0$. Thus both branches are strictly positive and a competing rooted tree has strictly lower limit score. The event that ordinary MRP chooses the true topology has probability tending to zero, regardless of how optimal-score ties are broken. It suffices that the rival beats the truth, even without identifying every alternative optimum. This is a finite symbolic substitution in the published comparison, with no need for estimated gene trees or missing taxa. [Thesis §4.2, equations (4.1), (4.2) and (4.5)](https://ir.canterbury.ac.nz/server/api/core/bitstreams/2e93f0fb-082c-42d8-93c9-4e3798346618/content#page=1)

## Rooted-triplet MRP in the same setting

Take the rooted triple induced by each gene tree on each three-taxon set. The matrix character for a triple uses the two sisters as its ones, the third species and the reference outgroup as its zeroes, and missing states for taxa outside the triple. Its parsimony cost on a candidate is one if the candidate displays the triple and two otherwise. Every three-taxon set is represented because the original gene trees are complete. [Wang and Degnan (2011)](https://doi.org/10.2202/1544-6115.1611)

For a species triple with positive internal length $\tau$, the MSC probability of the correct gene triple is $1-\tfrac23e^{-\tau}$, compared with $\tfrac13e^{-\tau}$ for either alternative. Minimizing the limiting triplet MRP score therefore favors the true triple on every set. A rooted binary tree is determined by its rooted triples, so the true species tree is the unique limit minimizer. The averaging argument needs independence across loci. The rooted triples obtained from the same gene tree may be dependent. This matches the original assumptions and explains why changing the encoding changes the limiting result. [Original paper, Proposition 5 and Theorems 2–3](https://doi.org/10.1093/sysbio/syp008)

Searches of the catalogue, packages and all GitHub PR states found no existing exact-ID answer. The nearby rooted-triple algorithm work concerns computing R-star consensus, rather than the ordinary MRP inconsistency comparison. The separate ML supertree literature contains an MRP counterexample under a different exponential error model and does not supply the MSC example used here. [Steel and Rodrigo (2008)](https://doi.org/10.1080/10635150802033014)
