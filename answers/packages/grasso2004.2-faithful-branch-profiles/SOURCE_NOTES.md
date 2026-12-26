# Source, prior-work and scope notes

## Original question

Catalogue identifier: `grasso2004.2`, from [questions.tsv](https://github.com/vltanh/phylogenetics-open-questions/blob/f1b72f26a0a0763302ac7caf90e0f060fc6fd719/questions.tsv).
The selection and prior repository-work exclusions are recorded separately in
[SELECTION.md](SELECTION.md).

Grasso and Lee, *Combining partial order alignment and progressive multiple
sequence alignment increases alignment speed and scalability to very large
alignment problems*, Bioinformatics 20 (2004), 1546–1556,
[doi:10.1093/bioinformatics/bth126](https://doi.org/10.1093/bioinformatics/bth126).
Primary [article PDF](https://academic.oup.com/bioinformatics/article-pdf/20/10/1546/48905946/bioinformatics_20_10_1546.pdf).
The discussion on p. 1554 identifies the inadequacy of fixed residue-pair
scores for PO-MSA comparisons: scores against random queries grow as the graph
offers more choices. It calls for profile or information-based scoring.

The same paper explains that PO-MSA nodes retain sequence identities and
positions and that path recombination is intentional. Therefore the result
here is about a scorer that discards linkage, not a defect in all PO-MSA
representations. The empirical-path mixture and a recombination model are
different valid modeling choices.

## Prior work that prevents broader novelty claims

Andreas Biegert, *Context-specific Methods for Sequence Homology Searching and
Alignment*, LMU Munich dissertation (2010),
[primary repository](https://edoc.ub.uni-muenchen.de/16691/),
[PDF](https://edoc.ub.uni-muenchen.de/16691/1/Biegert_Andreas.pdf).
Chapter 5 already introduces partial-order HMMs and profile/profile alignment.
Sections 5.2.2–5.2.4 assign probabilities from sequence and alternative-alignment
weights, including local transition weighting in equation 5.19. Thus this
package does not introduce the first probabilistic POA score. Local weighting
can intentionally define a recombinant distribution; the present criterion
asks when it also preserves a supplied complete-path distribution.

R. C. Carrasco and J. Oncina, *Learning deterministic regular grammars from
stochastic samples in polynomial time*, RAIRO – Theoretical Informatics and
Applications 33 (1999), 1–19,
[doi:10.1051/ita:1999102](https://doi.org/10.1051/ita:1999102),
[primary PDF](https://www.numdam.org/item/ITA_1999__33_1_1_0.pdf).
Continuation equivalence and minimal stochastic deterministic automata are
established. Our deterministic residual-state argument is a finite direct
specialization with original POA vertex tags; it is not presented as a new
general automata minimization theorem.

The rank-one independence criterion and the likelihood-ratio/Markov bound are
elementary background, proved directly for the formal package. They are not
claimed as new probability theory. Related probabilistic graph models also
include jumping profile HMMs; a checked primary example is Schultz et al.
(2006), [doi:10.1186/1471-2105-7-265](https://doi.org/10.1186/1471-2105-7-265).

## Contribution boundary

The deliverable ties original weighted path records to an exact local-fusion
test, a concrete variable-length canonical generator, a necessary and
sufficient deterministic node-splitting criterion, a sharp repeated-diamond
obstruction, and a runnable proper substitution/deletion scorer. The sparse
algorithm preserves vertex identities and allows arbitrary finite positive
rational path weights, duplicate paths, empty paths and differing lengths.

The generic algebra is proved in Lean source over the rationals. Runtime
operation counts and equivalence of the Python implementation to the Lean
functions are explained and independently checked, not formally verified.
No statement claims improved biological accuracy, a complete POA aligner,
optimal hidden-state compression, or exhaustive publication-priority
certification. This is partial progress on the original question.

Sources were checked on 29 November 2026. No source authors were contacted.
