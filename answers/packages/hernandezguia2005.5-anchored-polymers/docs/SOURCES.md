# Sources and scope

- María Hernández-Guía, Roberto Mulet and Sergio Rodríguez-Pérez give a directed
  polymer representation in § II and the two-row move diagram in Fig. 3. Section
  III, p. 031915-4, says fixed residues and a phylogenetic tree are omitted from
  the implementation. The final outlook on p. 031915-8 asks for biologically
  relevant constraints to narrow the alignments. Equations (1)–(2) use a
  sum-of-pairs score with an isolated-gap penalty. The draft uses known residue
  positions and an explicit singleton extension of the move diagram. [Original
  article](https://doi.org/10.1103/PhysRevE.72.031915)
- Gene Myers, Sanford Selznick, Zheng Zhang and Webb Miller formalize strict
  and weak residue-position constraints in § 2. Theorem 1 and its
  strongly-connected-components algorithm in § 3, author PDF pp. 4–6, give
  feasibility in the absence of a directed cycle with a strict edge. Their
  topological-sort witness puts distinct components in distinct columns. The
  manuscript uses this result and checks forbidden co-alignments inside an
  individual atom separately. [Author
  PDF](https://publications.mpi-cbg.de/Myers_1996_5472.pdf#page=4)
- Pecan applies posterior support and consistency-based constraints to guide
  whole-genome alignment. Lu and Huang, § 2, use ordered motif patterns with
  approximate occurrences, while their progressive extension appears in § 3.
  Chung, Lu and Tang, § 1, distinguish Myers-style specified positions from
  pattern occurrences and study algorithms and hardness for the latter model.
  [Chung, Lu and Tang](https://doi.org/10.1016/j.dam.2007.06.016), [Pecan
  article](https://doi.org/10.1101/gr.076554.108) and [Lu and Huang
  article](https://doi.org/10.1093/bioinformatics/bth468)
- The repository and GitHub all-state searches of the stable ID, paper ID,
  and fixed-residue alignment terminology located related answers. PR #1393
  gives reversible whole-row/profile moves. PR #1380 models the unconstrained
  score landscape. PR #1398 specifies the singleton extension and the paired
  scoring convention used here, and addresses replica exchange for unanchored
  polymers. The new graph classification concerns feasible singleton moves
  after making residue equalities hard. [PR #1393](https://github.com/vltanh/phylogenetics-open-questions/pull/1393),
  [PR #1380](https://github.com/vltanh/phylogenetics-open-questions/pull/1380),
  and [PR #1398](https://github.com/vltanh/phylogenetics-open-questions/pull/1398)
- Related all-state records include a certificate for fragment anchors and
  recursive cuts and an exact A-star search for motif-band constraints. The
  present answer gives the component characterization and repair for supplied
  individual residue positions and associated order or separation rules.
  [PR #947](https://github.com/vltanh/phylogenetics-open-questions/pull/947)
  and [PR #1407](https://github.com/vltanh/phylogenetics-open-questions/pull/1407)
