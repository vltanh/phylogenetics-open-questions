# Missing species and repeated copies in the loss–crossing identity

The extension below treats the per-duplication mixed-clade construction in Eulenstein, Mirkin and Vingron's Proposition 5. Given a gene duplication $g$ with species image $u$, call a vertex in the species subtree at $u$ **mixed** when its clade contains a label from each child subtree of $g$. Count one pair for each such internal species vertex, including $u$ if internal. Write $R$ for the sum over duplications. This makes the binary-tree count behind Proposition 5 explicit. In the singly labelled, fully sampled case every leaf of a truncated annotation is nonmixed. The two corrections below vanish, so $R=L-D$ agrees with the numerical crossing term in Theorem 6. The convention here explicitly counts the duplication image when it is an internal species vertex. Mixed species leaves become possible with repeated copies. [Original definitions and Section 4, p. 146](https://doi.org/10.1089/cmb.1998.5.135)

Let $n$ be the number of gene leaves, $q$ the number of represented species and $r$ their species LCA. Inside the species subtree rooted at $r$, let $F$ count vertices with exactly one child clade containing observations. Equivalently, $F$ counts maximal empty clades inside this subtree. Use ordinary LCA duplication and loss counts $D,L$ as in the [published reconciliation result](README.md). Then

$$
L=R+D-(n-q)+F.
$$

In particular the original numerical identity survives exactly when the number of extra gene copies equals the number of maximal empty clades inside the origin. With a gene cherry labelled $(a,a)$, the origin is the species leaf $a$, giving $D=1$ and $L=R=0$. In species tree $((a,b),c)$, gene tree $(a,c)$ has one loss, at the empty sibling $b$, and has no duplications. These examples give the two corrections separately.

### Proof

For each species vertex $s$ below or equal to $r$, let $k_s$ count gene leaves in its clade, $d_s$ count duplications mapped exactly to $s$, and $h_s$ count maximal rooted gene subtrees all of whose species labels lie in that clade. In particular $h_r=1$, including when $r$ is a species leaf. For $s\ne r$, these maximal subtrees have parents with images strictly above $s$. Thus $h_s$ counts gene edges whose image path crosses the species edge into $s$. Write $H=\sum_{s\ne r}h_s$ for the sum of all gene-edge image distances. Each of the $n-1-D$ speciations saves two losses in the path formula, so

$$
L=H-2(n-1-D).
$$

For an occupied internal species vertex $s$, restrict the gene tree to its $k_s$ occurrences. Exactly $k_s-1$ gene vertices branch in this restriction. Of these, $k_s-h_s$ lie inside its $h_s$ maximal full subtrees, by the binary-tree leaf count. Each remaining branching vertex has image strictly above $s$ and is a duplication, since both children have descendants in the same daughter branch towards $s$. These $h_s-1$ vertices contribute one pair each to $R$ at $s$. Among the gene vertices mapped exactly to $s$, precisely its $d_s$ duplications also contribute. Vertices mapped strictly below $s$ have $s$ outside their annotation. Hence the contribution at each internal $s$ is $h_s-\mathbf{1}_{k_s>0}+d_s$, including the empty case.

Let $I$ count occupied internal species vertices in the origin subtree. On a terminal species $t$, the $h_t$ maximal gene subtrees have a total of $k_t-h_t=d_t$ internal vertices, all duplications. Summing the preceding count over internal species vertices gives

$$
R=(H+1)-\sum_{t\text{ terminal}}h_t-I+
       D-\sum_{t\text{ terminal}}d_t
  = H+1-n-I+D .
$$

The occupied species subtree has $q$ leaves, $q-1$ vertices with two occupied children and $F$ vertices with one. Substituting $I=q-1+F$ and eliminating $H$ proves the formula. This also gives a linear-time evaluation of $R$ from the LCA event counts and one species-tree traversal.

Zhang's Theorem 3.1, Remark 1 and equation (3) already give a copy-number and missing-species correction for the **deep-coalescence** count $E$. In the notation here, $E$ sums $h_s-1$ over the occupied proper descendants of $r$. Zhang’s restriction retains unary vertices, so its size is $q+I$. The LCA images and the distances between them are unchanged when unsampled side clades are pruned with their attachment vertices retained. The path-distance loss count therefore remains $L$ in Zhang’s equation, which gives $E=L-2D+2(n-q)-F$. The mixed-clade count above satisfies $R=E+D-(n-q)$ by the internal-vertex count in the proof. This relates the published correction to the specific crossing and annotation statistics of Eulenstein et al. [Zhang, §3, equation (3)](https://doi.org/10.1109/TCBB.2011.83)

### Loss annotation

For each duplication, truncate its species subtree when a clade first becomes nonmixed or a species leaf is reached. Its internal vertices are exactly the mixed internal vertices. Its leaves are the maximal nonmixed clades counted by the original annotation and any mixed species leaves. For a fixed observed species with $k$ copies, exactly $k-1$ gene vertices branch in the tree restricted to those copies. Each is a duplication with that species as a mixed leaf. Summing the binary-tree identity across duplications gives $R+D-(n-q)$ nonmixed frontier clades, counted with multiplicity across duplications. The $F$ additional losses in $L$ account for clades with no sampled gene family member inside the inferred family origin.

### Lean formalization

The [formal model](lean/CrossingCounts/Defs.lean) uses binary trees with a distinct position for each gene occurrence and distinct labels at species leaves. It takes the species subtree rooted at the LCA of the represented labels. A gene edge enters a proper clade when its child’s labels are contained there and its parent’s labels are not. The duplication predicate compares each fork’s labels to the species daughters at its LCA. The crossing count uses the two contributions in the proof, external retained gene forks and duplications mapped to the clade.

[TreeCounts.lean](lean/CrossingCounts/TreeCounts.lean) proves the restriction and maximal-subtree identities. [Balance.lean](lean/CrossingCounts/Balance.lean) proves the corrected loss count and the mixed terminal count. [Annotation.lean](lean/CrossingCounts/Annotation.lean) proves the frontier identity for the forest of truncated annotations. The manuscript identifies that forest with the per-duplication annotations and explains the equivalence with the path-distance definition of ordinary LCA loss. Lean, NanoDa and verified Con-Ron accepted all seven targets.

Run `python check.py` to reproduce the finite comparisons. The checker uses both independent LCA/path distances and the clade predicates used by Lean. They agree in all 87,139 combinations and recover the mixed-clade, nonmixed-frontier and strict-intermediate identities. Run `lake build` from `lean/` to build the pinned formalization.

OpenAI Codex derived and formalized the extension at The-Anh Vu-Le’s direction. Eulenstein, Mirkin and Vingron provided the single-copy identity, and Zhang supplied the related deep-coalescence correction.
