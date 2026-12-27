# Probabilistic parameterization of BLAST-style local scores

Eddy's question `eddy2008.12` concerns transferring BLAST's acceleration ideas to profile HMMs and using probabilistic models with traditional local aligners. HMMERHEAD implements the first direction with word hits, ungapped extension and gapped filtering. HMMER3 uses an ungapped dynamic-programming filter. [Eddy 2008, Discussion](https://pmc.ncbi.nlm.nih.gov/articles/PMC2396288/) · [HMMERHEAD, Methods](https://doi.org/10.1186/1471-2105-11-431) · [HMMER3, Figure 1](https://pmc.ncbi.nlm.nih.gov/articles/PMC3197634/)

The [manuscript](docs/paper.pdf) gives exact likelihood ratios for affine scores on marked collinear paths, including one hit or an arbitrary number of ordered, nonoverlapping hits. Independent geometric lengths give explicit convergence conditions and a generator. A fixed-length likelihood ratio is available for every positive weighting in this topology.

## Reference implementation

Python 3.10 or later is sufficient. The calculation uses rational odds and displays bit scores as floating-point logarithms.

    python3 checks/local_odds.py XYX XXY --alphabet XY --geometric 1/2 1/2
    python3 checks/local_odds.py XYX XXY --alphabet XY --ordered-gaps
    python3 checks/verify.py
    python3 checks/verify_independent.py

The default normalization conditions on the query and target length. `--geometric` sets independent query and target continuation probabilities and enables sampling when the geometric model converges. `--single` limits the number of local hits to zero or one. Between matches the default topology allows one gap run in either word. `--ordered-gaps` also allows a run in the first word followed by a run in the second. The first gap residue incurs opening plus extension.

The candidate-rescoring input is a query, a target FASTA and a tabular file with one subject ID per line. The IDs match the first token of each FASTA header. Optional `--matrix` and `--background` arguments accept an integer substitution matrix and a JSON object with single uppercase symbols as keys and positive, normalized rational probabilities as values. The output uses the supplied odds unit `--base`. Candidate screening, calibration after selection, default BLAST E-values and upstream integration are separate tasks.

## Lean and archive

Lean proves normalization of the independent geometric null, the scalar renewal sums and cutoff algebra, pathwise generator factorization and the finite recursion on empty words and singleton pairs. The sums over annotated cores and unrestricted paths and the fixed-length averaging proof at general lengths are manuscript arguments.

    cd lean
    lake build
    lake env lean scripts/Audit.lean

The [standalone archive](submission/palomar-submission.tar.gz) contains the manuscript, Python reference and checks, and the pinned Lean project.

Sean R. Eddy posed the question. The-Anh Vu-Le directed the research.
