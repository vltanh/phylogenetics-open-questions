# Aligning equivalent RNA folds without matching every branch pair

## Original question

Sankoff's §3 defines an external pair as one in no enclosing loop. A pair accessible from a closing pair is an immediate child in the noncrossing nesting structure. Section 4 defines branching equivalence by taking the ordered endpoints of every external pair and every pair accessible in a multiple loop. The two endpoint lists must have the same length and induce the same pairing pattern. The algorithm separately requires that corresponding endpoints occupy the same alignment columns. The direction on p. 824 asks to weaken that alignment requirement while considering equivalent structures. The original objective adds the folding free energies and the sequence edit cost, which charges replacements, insertions and deletions. [Sankoff (1985), §§2–4 and 6, pp. 811, 813, 817–819 and 824](https://doi.org/10.1137/0145048) · [Author's PDF](https://assets.uniweb.app/dist/ACW2kvDpcyaRduRYiJC22o/base.pdf)

## Exact pairwise alignment of supplied folds

Blin, Denise, Dulucq, Herrbach and Touzet take two fixed noncrossing arc-annotated sequences and minimize the sum of edit costs from a common noncrossing arc-annotated supersequence to the two input sequences. Their model III includes arc removal (discarding a pair and both endpoints in one projection), arc alteration (retaining one endpoint), and arc breaking (retaining both endpoints as unpaired bases). Section V-B, Case 2 permits an arc removal even when the removed arc encloses material that still participates in the alignment. Theorem 7 and Table IV give the exact recurrence and traceback. Theorem 8 gives $O(n_A n_B(d_A+d_B)^2)$ time and $O(n_A n_B(d_A+d_B))$ stored scores, where $n_A,n_B$ are the tree sizes and $d_A,d_B$ their maximum degrees. For input lengths at most $n$, these are $O(n^4)$ time and $O(n^3)$ stored scores. [Blin et al. (2010), §II and §V, Theorems 6–8 and Table IV](https://doi.org/10.1109/TCBB.2008.28) · [Author manuscript, §V pp. 8–10](https://perso.lisn.upsaclay.fr/denise/publications/RNAalign.pdf#page=8)

Here is an instance of their arc-removal rule. Parentheses represent pair endpoints, dots are unpaired bases, and hyphens are gaps. Both rows give a single hairpin after gaps are removed. Their external pairs therefore correspond under Sankoff's branching equivalence.

~~~text
Fold A       (-...-)
Fold B       -(...)-
~~~

In the seven columns, the arcs of the common supersequence are $(1,7)$ and $(2,6)$. Each projection removes the other row's arc and its endpoints. The two arcs are nested, and the three hairpin positions can be aligned by using the same letters in those columns. Both external pairs remain in their respective input folds and neither pair's endpoints align to the other pair's endpoints. To make the same example with pairs accessible in a multiple loop, append an identically aligned hairpin to both rows and enclose them in one jointly aligned pair. The two projected folds now have a common branching pair with two children, of which the first child's endpoints are gapped. These are feasible alignments under the published edit rules. The best alignment depends on the supplied edit costs. [Blin et al. (2010), Definition 2 and §V-B, Case 2](https://perso.lisn.upsaclay.fr/denise/publications/RNAalign.pdf#page=8)

## Scope of joint folding and alignment

Dynalign II also permits unaligned paired domains while predicting two folds. Its exterior recurrences use single-sequence folds for an inserted domain (Fig. 3 and equations (19)–(26)), and equations (14)–(18) allow different numbers of branches below a conserved pair. Equation (2) uses nearest-neighbor fold energies, gap penalties and affine domain insertion penalties, and the structural alignment does not score sequence identity. The full recursions have $O(N_1^3N_2^3)$ time and $O(N_1^2N_2^2)$ memory and use alignment constraints in practice. [Fu, Sharma and Mathews (2014), pp. 13940–13944](https://doi.org/10.1093/nar/gku1172)

The supplied-fold result gives an exact relaxation for pairwise alignment with a structural edit score and a noncrossing supersequence. Dynalign II extends joint folding and alignment under its own structural and scoring rules. The literature checked leaves open the joint optimization in Sankoff's formulation with branching equivalence and his original objective retained, relaxing the prescribed alignment of the corresponding branch pairs.

The closest repository discussion was the screening note in PR #396, which identified Dynalign II and left this exact scope to be checked. The catalogue and open and closed PRs were searched on 2026-12-01. [Earlier repository screening](https://github.com/vltanh/phylogenetics-open-questions/pull/396)

Mathematical credit belongs to the cited authors. OpenAI Codex checked the source definitions and drafted this scope note for the Formal Phylogenetics catalogue.
