# Source and novelty audit

## Original question

Jens Gramm, *Fixed-Parameter Algorithms for the Consensus Analysis of Genomic Data*, doctoral thesis, Universität Tübingen, 2003, §9.4, printed pages 164–165 (PDF pages 177–178).

Primary source: https://d-nb.info/973911271/34

The source explicitly conjectures fixed-parameter tractability for multiple sequence alignment under the sum of all pairwise Hamming distances and proposes studying normalized parameters. It does **not** prescribe an MSA normalization. The present choice `floor(K/(m−1))` is therefore a specified strengthening, not a quotation of the original parameter.

The score is Hamming distance on padded rows. A gap is one additional symbol; gaps are not removed when comparing two padded rows. Columns with two gaps contribute zero. No affine gap initiation is included. The result does not transfer automatically to arbitrary scoring matrices, signed rewards, or length-independent gap costs.

## Prior parameterized hardness

H. L. Bodlaender, R. G. Downey, M. R. Fellows and H. T. Wareham, *The parameterized complexity of sequence alignment and consensus*, Theoretical Computer Science 147 (1995), 31–54.

- DOI: https://doi.org/10.1016/0304-3975(94)00251-D
- Author PDF: https://homepages.ecs.vuw.ac.nz/~downey/publications/sequence_alignment.pdf

The hardness parameters in that work include the number of strings and common-subsequence length, under the scoring models specified there. They do not contradict this normalized total-Hamming-cost theorem. The source paper's publication year is 1995; a later PDF upload date is not its publication date.

## Search and attribution

Targeted searches combined multiple sequence alignment, fixed-parameter tractable, cost parameter, normalized cost, Gramm, identical strings, and parameterized alignment. No matching resolution of this normalized formulation was found. This is a bounded search, not a certification of publication priority. The main mathematical claim is marked as a draft result and remains subject to external review.

Classical multidimensional alignment dynamic programming, shortest-path recurrences, diagonal banding, duplicate grouping as a general technique, and finite averaging/minimization are background. The claimed research contribution is the exact source-preserving duplicate synchronization combined with the sharp multiplicity bound and the `K/(m−1)` band, yielding the unrestricted normalized-parameter algorithm.

Existing repository and PR packages were screened before selection. Earlier work includes `ukkonen1985.1`, `kobayashi1998.2`, `waterman1984.1`, `kececioglu1993.5`, `gusfield1993.1`, `akutsu2000.2`, `zhai2017.2`, `zhai2017.7`, `ravi1998.2`, and `pevzner1992.2`. None is relabelled as this result.

## Routes not pursued

The initial optimization-family screening considered stronger general affine-gap approximation, tree-median candidate bounds, concave-gap pruning, and promised trace-greedy counterexamples. Their easy routes either overlapped prior work, required a substantially different input model, or did not yield a defensible broad theorem. They were not packaged as solutions. The normalized SP-cost question passed the source and proof gates and became the single question in this directory and PR.

No author was contacted. No external submission was made.
