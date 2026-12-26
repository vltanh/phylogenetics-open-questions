# Source and verification report

Gramm lists the deletion-budget question in §10.1.2 on printed pp. 172–173. The input consists of complete ternary genotype rows. The budget counts whole individuals. It does not count edit distance, individual genotype entries, sites or segregating fragments. Eskin, Halperin and Karp explicitly prescribe an all-zero ancestor in their removal problem. The manuscript treats this convention and the free-ancestor perfect-phylogeny convention. [Gramm](https://d-nb.info/973911271/34) · [Eskin, Halperin and Karp, technical report, Lemma 2.1 and §6](https://digicoll.lib.berkeley.edu/record/134789/files/CSD-02-1196.pdf)

Gramm's discussion mentions an equivalence with Edge Bipartization. EHK Theorem 6.1 supplies the graph-to-genotype hardness direction. Wernicke's Theorem 7.9 gives a parameter-preserving reduction in the same direction, using auxiliary rows, and discusses the missing reverse direction on pp. 111–112. The present graph construction keeps precisely one row per edge and works after every subset of row deletions. [Wernicke, §7.3.1](https://wwwmayr.in.tum.de/forschung/BFAM/material/snp_dipl.pdf)

[Elberfeld, Lemma 3.1](https://arxiv.org/pdf/0905.0602#page=4) describes parity propagation in the directed problem. The [intersecting supports argument](https://github.com/vltanh/phylogenetics-open-questions/blob/25117dc172f3ba1dfab590c7afd0997fb492a928/answers/packages/gramm2003-consensus.34-intersecting-supports/README.md) treats the case h at most one via paths between complementary profiles. Here each group can contain overlapping supports. Exterior profiles enter only through endpoint owners and through the test of phase-independent pairs.

## Formal interpretation

`Matrix` uses `some b` for a homozygous call and `none` for a heterozygous call. `fitsPhase` tests every pair of sites with the zero ancestor included only in the prescribed version. `forced` includes the chosen phases of wide rows. `inevitable` is independent of all phases. `equations` uses the missing parity opposite to the common diagonal. This is equivalent to the affine constraints in Theorem 4 even if no row needs the diagonal.

`separated` allows a label per row and requires equal labels for rows sharing two heterozygous sites. Each component can use the index of any member. `bounded` counts distinct supports of size at least two in a label class. `sampling` selects the exterior owners, `block_extension` lifts a feasible restriction to a group and `combine` joins the phases. `rowSearch` quantifies over every possible minimal incompatible restriction at a failing node. A deletion witness may include indices outside the current row set, which can always be removed from the witness without increasing the cost.

Lean proves the fixed-plan criterion, plan count, search equivalences, graph encoding, parity characterization and overlap theorem for every grouping that keeps shared site pairs together. The binary tree interpretation, odd-cycle application, polynomial cost analysis and Python implementation are outside the kernel proofs.

The proof library and Solution use only the permitted standard axioms. The independent Challenge has statement placeholders. The local audit checks dependencies of the library and Solution. Comparator checks the registered statements with Lean, Nanoda and Con-Ron.

## Independent tests

The oracle enumerates binary string pairs, reconstructs the ternary calls and checks all resolved projections directly. The exhaustive option determines deletion optima on multisets of up to four three-site rows by recurrence on proper submultisets. Both solvers are tested at the optimum and immediately below it when positive. Each minimal conflict extracted in this comparison is checked for incompatibility and feasibility of every one-row deletion. Direct colouring supplies the graph optimum on four vertices. Longer odd cycles, nested wide supports, repeated rows and seeded random inputs exercise both ancestor conventions.
