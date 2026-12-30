# Near-optimal pairwise alignment ensembles

Roshan and Livesay ask for alternative ways to generate plausible alignments for a given sequence pair. Their Eq. (1) obtains a residue-pair probability by summing normalized weights over alignments containing that pair. Section 2.2 defines ProbAlign's weights from exponentiated alignment scores. [ProbAlign, Sections 2 and 4](https://doi.org/10.1093/bioinformatics/btl472)

## Constrained match witnesses

Zuker's method recovers high-scoring alignments constrained to contain a specified residue match. For a legal alignment score $S(A)$ and match $e$, let $B(e)$ be the maximum of $S(A)$ over alignments $A$ that contain $e$. A match occurs in a score neighborhood $S(A)\ge\tau$ exactly when $B(e)\ge\tau$. Taking a maximizer for each such match covers every attainable match in that neighborhood. Prefix and suffix maxima compute the constrained score, with gap states included where required. [Zuker](https://pubmed.ncbi.nlm.nih.gov/1920426/) · [Smoot et al., Algorithm](https://academic.oup.com/bioinformatics/article-pdf/20/6/953/48905355/bioinformatics_20_6_953.pdf)

Sierk et al. use this method with score neighborhoods defined relative to an optimum. Their pairwise structural comparisons use semiglobal scores with free end gaps. Their regression takes edge frequency, robustness and maximum bits per position as predictors of inclusion in structural alignments. The model-based decoder uses the resulting log odds as match scores. [Sierk et al., Figure 3 and Methods](https://doi.org/10.1186/1471-2105-11-146)

## Trace-distance representatives

SubOpt defines trace distance as the cardinality of the symmetric difference between the two sets of residue matches. Its dynamic program finds the best score for each feasible distance up to the supplied limit. The transition accounts for the match created by the new move and the reference matches newly present in the current prefix restriction. Section 2 presents the linear-gap recurrence. Section 3.1 uses a single maximizing traceback at each distance in the reported ensemble, with affine gap costs. [Clote, Lou and Denise, Sections 2 and 3.1 and Figure 1](https://bioinformatics.bc.edu/clotelab/pub/IASTEDfinal17may2011/paper.pdf)

## Match frequencies

For a global alignment of `AAAA` against `AA` with score $+2$ per match and $-1$ per gap position, the match traces at score at least $2$ use positions $12,13,14,23,24,34$ of the longer sequence. Picking the lexicographically first best witness for every attainable match produces the distinct traces $12,13,14,23,34$. The match between the longer sequence's second residue and the shorter sequence's first residue has frequency $1/5$ among those witnesses and $1/3$ among the full score-filtered traces. Match coverage and the probability measure on the ensemble are separate properties.

Roshan and Livesay posed the ensemble question. The cited authors developed the representative methods.
