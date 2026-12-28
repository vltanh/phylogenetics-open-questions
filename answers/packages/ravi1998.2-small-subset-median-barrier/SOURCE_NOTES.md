# Primary-source audit

## Original question and exact candidate rule

**R. Ravi and J. D. Kececioglu (1998), _Approximation algorithms for multiple sequence alignment under a fixed evolutionary tree_, Discrete Applied Mathematics 88,355–366.**

- DOI: https://doi.org/10.1016/S0166-218X(98)00079-1
- Full author manuscript inspected: https://www2.cs.arizona.edu/people/kece/Research/papers/RK98.ps
- Author publication catalogue: https://www2.cs.arizona.edu/people/kece/Research/publications.html

The PostScript was downloaded, converted to PDF and text, and the full relevant sections read. Its Section2, manuscript page4, specifies one Steiner sequence for every nonempty `q`-subset of leaves, for `q≤p`, followed by exact optimization over the candidate set. For `q<3`, the algorithm selects a leaf. The finite subset count in the runtime analysis explicitly begins at `q=1`; an empty-subset median is not included.

Section4, manuscript page9 / published page365, asks whether arbitrary-tree alignment using Steiner sequences of three leaves can attain a ratio below2. The Introduction and its footnote explicitly cover general metric spaces with polynomial-time fixed-size Steiner optimization; the sequence application uses edit distance and includes alphabet size in the preprocessing cost.

The present pool contains **all** tied medians of all nonempty subsets of size at most `p`. It is an enlargement of the source algorithm's choices, including its prescribed leaf choices for pairs. The lower bound therefore applies to every permitted tie choice. A star is a valid arbitrary tree; only its center needs a label.

The author's CMU publication link `https://www.contrib.andrew.cmu.edu/~ravi/align.pdf` currently returns a one-page printer-calibration document rather than the paper. It was not used as mathematical evidence; the Arizona PostScript is the substantive source.

## Prior positive results and implementation context

**Wang and Gusfield (1997), _Improved approximation algorithms for tree alignment_.**

- DOI: https://doi.org/10.1006/jagm.1997.0882
- Author PDF: https://www.cs.cityu.edu.hk/~lwang/research/jalg97.pdf

**Wang, Jiang and Gusfield (2000), _A more efficient approximation scheme for tree alignment_.**

- DOI: https://doi.org/10.1137/S0097539796313507
- Author PDF: https://www.cs.cityu.edu.hk/~lwang/research/siamj00.pdf

These are prior approximation schemes based on bounded components. The present family has unbounded star degree; it does not contradict the published binary/regular-tree results. The catalogue already records positive binary-tree progress, which is not recast as new.

**Lancia and Ravi (1999), _GESTALT: Genomic Steiner Alignments_, CPM1999, LNCS1645,101–114.**

- Full author PDF: https://www.contrib.andrew.cmu.edu/~ravi/gestalt.pdf

Section2 independently confirms the two-stage leaf-subset median pool followed by dynamic programming, and the practical choice `p=3`. It separately discusses heuristic median computation and subsequent local reoptimization. The present theorem concerns the exact original-leaf median pool, not every later refinement.

The generic leaf-medoid averaging bound is classical and is included with a full proof to establish sharpness on stars. It is not claimed as a new approximation algorithm.

## Scope and novelty check

The fourth-batch current PR inventory was screened for this ID and for alignment/median overlap. The earlier Pevzner guide-optimization result chooses a graph guide and proves NP-completeness; this result fixes the star, uses a different metric family and proves a candidate-pool approximation barrier. Prior trace-greedy obstructions are also different objectives and algorithms.

Searches for tree alignment, bounded leaf-set Steiner candidates, approximation lower bounds and the original authors' open question found the cited source and subsequent implementation/approximation work, but no matching all-candidate factor-two obstruction. This is a bounded literature check, not an exhaustive novelty certification. No source author was contacted.

The alphabet has `1+n+choose(n,p)` letters and the scoring table is supplied. The theorem therefore addresses the original general metric-input model. A fixed biological alphabet and fixed scoring table are not established by the construction. All labels remain arbitrary finite strings until the literal alignment proof rules out lengths other than one.
