# Proof and check report

The mathematical argument for Lemma 1 advances greedy embeddings of the current word and the violated word through the same feasible witness. A second researcher derived the same single-insertion rule independently and checked the bound including an append at the end. The search theorem uses one insertion per level. The infeasible-subfamily corollary retains the violated word at every failed node.

The original question appears in Dagstuhl §4.1, p. 146. Bulteau et al. proved the deletion analogue in CPM 2022, Theorem 1. Barish and Shibuya discuss SCS length above the longest input. Nicolas and Rivals give full-edit hardness by number of inputs, and Maji and Izumi include that number in their parameterized center listing algorithm. These restrictions are recorded in the paper. The catalogue's Denton 2012.3 and PR #213 concern alignment likelihood under a weighted formulation. Bulteau 2024.1 asks about two line trees, and Ravi 1998.3 concerns bottleneck tree alignment. None of these answers the insertion-budget question. Repository search included question/draft IDs and open and closed PRs. [Related PR #213](https://github.com/vltanh/phylogenetics-open-questions/pull/213)

## Executed checks

- The solver agreed with a direct optimum oracle at and below the optimum for all 32,768 families of binary words of length at most three.
- The scan satisfied its count and embedding conclusions for all 63,056 eligible binary triples in the specified ranges. Every one of the examples attaining the local branching bound for budgets 0 through 15 passed. A four-symbol Unicode example also returned its exact optimum.
- Two pdfLaTeX passes built the three-page manuscript. The registry metadata and Lean source policy checks ran. The eight theory, Challenge and Solution theorem signatures were compared statically.

## Lean obligations

Seven implementation declarations contain an explicit proof hole. They are `candidate_count`, `candidate_insertion`, `preserve_witness`, `decision`, `returned_witness`, `node_bound` and `small_obstruction`. The empty-family declaration has a proof term. The standalone Challenge contains eight specification holes. Lean compilation, the axiom audit, Comparator and kernel checks were deferred. The unit-cost runtime estimate and optimization from repeated decision are paper arguments. Registry submission was deferred.
