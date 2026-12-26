# Sources and verification

Saha and Bayzid's September 20, 2026 preprint revision asks for multicopy family input in the Discussion, p. 10. Equation (1) defines the rooted candidate recurrence and equations (3)–(5) define the transition weights. The upper common ancestor assigns an agreeing triplet to a single transition. [STELAR-X v2](https://doi.org/10.1101/2025.11.22.689894)

ASTRAL-Pro Definitions 1–4 use tagged trees, speciation-driven quartets and quartet-equivalence classes. DISCO Algorithm 1 produces singly labeled trees from a rooted tagged family tree. The draft's species-level correction and pair-of-branchpoints tag criterion give a copy-normalized rooted triplet objective. [ASTRAL-Pro](https://doi.org/10.1093/molbev/msaa139) [DISCO](https://doi.org/10.1093/sysbio/syab070)

Markin and Eulenstein's Theorem 4.2 shows strict modal quartet dominance for uniform sampling from extant copies when the four species are represented. The argument for Theorem 4.1 applies this premise to a larger species tree. A known external species lets these quartet orientations specify rooted ingroup triples. The draft uses this population premise for untagged anchored scores on true gene trees, with one lineage sampled from every extant locus-tree copy. The constrained optimum also requires a candidate set containing the true tree. [DLCoal theorem](https://doi.org/10.1093/bioinformatics/btab414)

The executable checker compares all rooted, annotated and anchored scores with explicit copy choices and checks the candidate dynamic program against exhaustive candidate trees. It also tests prepared species indices without scanning labels absent from a locus. The Lean Solution covers the distinct-species and distinct-arm identities, the weighted double-counting consequence of branchpoint incidence, and global score ordering given strict local modes. The manuscript gives the tree-incidence, tagging, sampling and complexity arguments.

Saha and Bayzid formulated the question. The-Anh Vu-Le directed the research.
