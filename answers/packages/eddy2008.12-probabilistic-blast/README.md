# Probabilistic parameterization of BLAST-style local scores

The [paper](docs/paper.pdf) addresses both directions of `eddy2008.12`.
HMMERHEAD implemented BLAST-style word hits, drop-off extension and gapped filtering for profile HMMs. HMMER3 uses a later dynamic-programming filter with analogous ungapped evidence. [Eddy 2008, Discussion](https://doi.org/10.1371/journal.pcbi.1000069) · [Johnson, Eddy and Portugaly 2010, Methods](https://doi.org/10.1186/1471-2105-11-431) · [Eddy 2011, Figure 1](https://doi.org/10.1371/journal.pcbi.1002195)

For the reverse direction, the package gives a normalized likelihood-ratio model for affine local scores against a specified independent background. It handles one core or arbitrarily many marked collinear, nonoverlapping cores. The paper gives necessary and sufficient convergence criteria for geometric lengths, explicit generators and exact fixed-length rescoring. The latter remains available when the geometric criteria fail.

## Run the reference implementation

Python 3.10 or later is sufficient. Computation uses rational odds and reports binary log ratios.

```sh
python checks/local_odds.py AWA AWA --alphabet AW --geometric 1/2 1/2
python checks/local_odds.py AWA AWA --alphabet AW --ordered-gaps
python checks/verify.py
```

The default normalizer conditions on the query and target length. `--geometric` sets independent query and target length continuations for an unconditional model and enables an exact sample. `--single` limits to zero or one local hit. By default the core permits at most one gap run between matches. `--ordered-gaps` also allows a run in the first word followed by a run in the second. Adjacent marked cores can retain their boundary. The default affine convention charges `--gap-open` plus `--gap-extend` per run residue, including the first residue.

To rescore BLAST candidates, provide a single query sequence, a subject FASTA and the candidate IDs emitted by `blastp -outfmt '6 sseqid'`. The first token of each FASTA header must match the corresponding ID. `--matrix` accepts an integer BLAST-style matrix with symbol labels. `--background` accepts a normalized JSON symbol-to-probability map with probabilities encoded as numbers or rational strings. Choose `--base` for the intended rational odds unit. [NCBI custom output documentation](https://www.ncbi.nlm.nih.gov/sites/books/NBK569862/)

```sh
python checks/local_odds.py ACDEFG --targets-fasta targets.fa --candidate-ids candidates.tsv \
  --matrix matrix.txt --background background.json --gap-open 11 --gap-extend 1
```

This step scores the supplied candidate list exactly under the package's model. The seeding run, NCBI BLAST's E-values, native program integration and benchmarks on biological databases are outside the result. The marked pair model does not reuse query states across domains of a target.

## Checks and Lean draft

The checks use exhaustive short strings and marked paths to verify both dynamic programs, finite normalizers, the generator's individual path masses, and the convergence cutoffs. A separate fixture checks that FASTA candidate rescoring matches individual queries.

The [Lean draft](lean/LocalHitOdds/Main.lean) contains ten unfinished theorems. The archive includes the manuscript, code, checks and standalone pinned Palomar configuration. Lean compilation and Comparator were deferred.

Sean R. Eddy posed the question. The-Anh Vu-Le directed the research. OpenAI Codex developed the mathematical result, implementation, checks and Lean statements.
