# Selection, prior work, and remaining questions

## Audit snapshot: 29 November 2026

The starting `main` commit was `0960bcc7`. The supertree/tree-merging family
contains 77 theoretical questions. The screen inspected all fetched origin
branches and their top-level paths, commit history, and the titles/bodies of
all 286 pull requests available at selection time. Exact `jansson2023.4`
searches returned no prior package or PR. Semantic searches included leaf
budget, leaf selection, densest subgraph, and densest hypergraph.

Earlier candidates were prioritized by age, feasibility, and impact. Several
were excluded because they were already approached: Wilkinson consensus
properties (including later-literature resolutions), Gent's ultrametric
encoding, Steel's parent-consensus questions, MinRS/MinIS exact algorithms,
and weighted q-MAXRTC. In particular, PR 169 already covers arbitrary
nonnegative weighted triplets, so `jansson2023.3` was not treated as untouched.
PR 37 addresses `jansson2023.2`, which fixes the internal-vertex budget on
the full taxon set. That objective differs from the retained-leaf budget here.

## Primary sources inspected

1. Jansson, Mampentzidis, Sandhya (2023), *Building a small and informative
   phylogenetic supertree*, Information and Computation 294, 105082.
   https://doi.org/10.1016/j.ic.2023.105082 .
   Full author PDF:
   https://www.df.lth.se/~jj/Publications/q-resolved_MAXRTC10_Inform_Comput_2023.pdf .
   Section 6, p.18, asks for a tree on a specified number of leaves maximizing
   displayed input triplets. The 2019 conference version predates the journal
   paper. Its internal-node optimization is not the leaf-budget problem.
2. Chlamtáč, Dinitz, Konrad, Kortsarz, Rabanca (2018), *The densest
   k-subhypergraph problem*, SIAM J. Discrete Math. 32, 1458–1477.
   https://doi.org/10.1137/16M1096402 .
   Full open conference paper:
   https://drops.dagstuhl.de/storage/00lipics/lipics-vol060-approx-random2016/LIPIcs.APPROX-RANDOM.2016.6/LIPIcs.APPROX-RANDOM.2016.6.pdf .
   The problem definition and published 3-uniform approximation bound are
   credited; the paper does not supply the phylogenetic correspondence.
3. Bourgeois, Giannakos, Lucarelli, Milis, Paschos (2017),
   *Exact and superpolynomial approximation algorithms for the densest
   k-subgraph problem*. https://doi.org/10.1016/j.ejor.2017.04.034 .
   Primary abstract and introduction checked for the source problem and
   parameterized-hardness background.
4. Downey and Fellows (1995), *Fixed-parameter tractability and completeness II*.
   https://doi.org/10.1016/0304-3975(94)00097-3 .
   The classical W[1]-completeness of INDEPENDENT SET transfers to CLIQUE
   by complementation. It is external complexity background, not a new result.
5. Aho, Sagiv, Szymanski, Ullman (1981), BUILD.
   https://doi.org/10.1137/0210030 .
   BUILD is used as existing compatibility-witness machinery, not claimed as new.

Searches combined the source title/ID with leaf selection, retained leaves,
densest, hypergraph, and maximum rooted triplets; both general scholarly
search and author/publisher primary sources were used. No direct prior
statement of the exact correspondence was located. This is a documented
search boundary, not an exhaustive novelty certification.

## Established and not established

The scoped result is a complete characterization on arbitrary compatible
weighted inputs, with a converse realizing every 3-uniform support hypergraph
on a known caterpillar. The common-outgroup graph reduction additionally
gives a simple height-two witness and exact positive-threshold extraction.

The reduction is elementary. Its intended value is identifying the entire
compatible-input optimization class and importing established algorithms and
obstructions, not presenting a new densest-subgraph algorithm.

The original broad question remains Partial. Open directions include useful
general incompatible-input algorithms, optimal approximation ratios, and
structural restrictions on the support hypergraph that improve tractability.
The full set of triplets of one tree is distinct from an arbitrary compatible
sparse subset; the latter is the class proved hard here.

Lean kernel checking, specialist novelty review and external Palomar
submission remain pending. No source authors were contacted.
# Publication-time refresh

The all-state PR inventory was refreshed to 325 entries before publication.
The 39 additions after the original 286-entry selection audit were checked
by question identifier and by the mathematical topics in their titles and
descriptions. No overlap with this leaf-budget correspondence was found.
This does not turn a bounded literature search into a publication-priority
certification.
