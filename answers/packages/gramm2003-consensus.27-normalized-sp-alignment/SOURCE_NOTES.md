# Source and novelty audit

## Original question

Jens Gramm, *Fixed-Parameter Algorithms for the Consensus Analysis of Genomic Data*, doctoral thesis, Universität Tübingen, 2003, §9.4, printed pages 164–165 (PDF pages 177–178).

Primary source: https://d-nb.info/973911271/34

The source conjectures fixed-parameter tractability for multiple sequence alignment under the sum of all pairwise Hamming distances and proposes studying normalized parameters. Its specific example `d/f(k)` concerns Breakpoint Median. This package chooses `floor(K/(m−1))` for alignment. Because this parameter is bounded by `K`, the result implies tractability for the original total-cost parameter as well.

The score is Hamming distance on padded rows. A gap is one additional symbol; gaps are not removed when comparing two padded rows. Columns with two gaps contribute zero. No affine gap initiation is included. The result does not transfer automatically to arbitrary scoring matrices, signed rewards, or length-independent gap costs.

## Prior parameterized hardness

H. L. Bodlaender, R. G. Downey, M. R. Fellows and H. T. Wareham, *The parameterized complexity of sequence alignment and consensus*, Theoretical Computer Science 147 (1995), 31–54.

- DOI: https://doi.org/10.1016/0304-3975(94)00251-D
- Author PDF: https://homepages.ecs.vuw.ac.nz/~downey/publications/sequence_alignment.pdf

The hardness parameters in that work include the number of strings and common-subsequence length, under the scoring models specified there. They do not contradict this normalized total-Hamming-cost theorem. The source paper's publication year is 1995; a later PDF upload date is not its publication date.

## Published alignment results

Bonizzoni and Della Vedova, Lemma 3, synchronize identical sequences in optimal SP alignments using the same choice of a row minimizing its total distance to outside rows. The present proof formalizes the corresponding nonincreasing replacement for arbitrary starting alignments and explicitly tracks weighted expansion. [Bonizzoni and Della Vedova (2001)](https://doi.org/10.1016/S0304-3975(99)00324-2)

Takács and Grolmusz, Theorem 4, give optimal unit-metric SP cost `binom(q,2)` for `q` distinct one-letter sequences. This is the previously known example used to attain the class-count bound for odd `q`. [Takács and Grolmusz (2021)](https://doi.org/10.1096/fba.2020-00118)

Araujo et al., §2.2, normalize the SP objective by alignment or induced pairwise lengths. Here the objective is total SP-Hamming cost and the row count scales the budget parameter. [Araujo et al. (2021)](https://doi.org/10.4230/LIPIcs.ISAAC.2021.40)

## Search and attribution

Targeted searches combined multiple sequence alignment, fixed-parameter tractable, cost parameter, normalized cost, Gramm, identical strings, and parameterized alignment. No matching resolution of this normalized formulation was found. This is a bounded search, not a certification of publication priority. The main mathematical claim is marked as a draft result and remains subject to external review.

Classical multidimensional alignment dynamic programming, shortest-path recurrences and diagonal banding supply the algorithmic background. The claimed contribution is the unrestricted normalized-parameter algorithm using the sharp multiplicity bound and `K/(m−1)` prefix band together with the published synchronization technique.

Existing repository and PR packages were screened before selection. Earlier work includes `ukkonen1985.1`, `kobayashi1998.2`, `waterman1984.1`, `kececioglu1993.5`, `gusfield1993.1`, `akutsu2000.2`, `zhai2017.2`, `zhai2017.7`, `ravi1998.2`, and `pevzner1992.2`. None is relabelled as this result.

## Routes not pursued

The initial optimization-family screening considered stronger general affine-gap approximation, tree-median candidate bounds, concave-gap pruning, and promised trace-greedy counterexamples. Their easy routes either overlapped prior work, required a substantially different input model, or did not yield a defensible broad theorem. They were not packaged as solutions. The normalized SP-cost question passed the source and proof gates and became the single question in this directory and PR.

No author was contacted. No external submission was made.
