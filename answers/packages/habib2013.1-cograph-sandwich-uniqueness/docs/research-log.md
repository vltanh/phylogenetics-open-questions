# Selection and literature record

Reviewed 29 November 2026. This package addresses `habib2013.1` from the repository's
theoretical combinatorics catalogue. The chosen scope is labelled cograph sandwiches with
inclusion-minimal completions. The interval-graph case remains unresolved here.

## Earlier target ruled out

`gusfield2004-fine.1` asks for linear-time site consistency on data derived by a galled tree.
The original conjecture appears in Gusfield, Eddhu and Langley (2004), Section 4.1:
[author PDF](https://csiflabs.cs.ucdavis.edu/~gusfield/informs.pdf).

This target is already answered by Asano, Evans, Uehara and Valiente,
*Site Consistency in Phylogenetic Networks with Recombination*, in *Algorithmics in
Bioinformatics*, Texts in Algorithmics 6 (2006), pp. 15-26. The authors' project report
explicitly states the linear-time result:
[primary project report](https://www.lab2.kuis.kyoto-u.ac.jp/keisan-genkai/reports/2007/NHC-Report-part-C.pdf).
The bibliographic details are also recorded on
[Uehara's publication page](https://www.jaist.ac.jp/~uehara/pub/books.html).
No new solution is claimed for this question.

## Selected question

The final author manuscript of Habib and Stacho,
*Unique perfect phylogeny is intractable* (2013), explicitly asks about uniqueness for
cograph and interval sandwiches after its unique-minimal chordal result:
[primary manuscript](https://www.cs.toronto.edu/~stacho/public/phyl_jour2.pdf), Section 9.
The distinction between labelled edge sets, isomorphism, minimality, and minimum cardinality
is essential and fixed explicitly in the paper.

Polynomial cograph sandwich feasibility is established in Golumbic, Kaplan and Shamir,
*Graph Sandwich Problems* (1995), with faster methods in Bui-Xuan, Habib and Paul,
*Competitive graph searches* (2008). These are cited background, not new contributions.

Searches for `unique cograph sandwich`, `unique minimal cograph`,
`minimal cograph sandwich uniqueness`, and `unique minimal sandwich intersection` found
the original question, feasibility algorithms, and related cograph-completion literature.
They did not identify a later source explicitly giving the present uniqueness application.
This is a bounded literature audit, not a definitive priority or novelty certification.

## Result and remaining work

Established: a general finite-set core criterion; exact feasibility-query reduction;
minimal-completion self-reduction; constructive second minimal completion; concrete cograph
specialization and prototype. The argument answers the cograph portion of the question and
extends to every class with tractable sandwich existence and recognition.

Still open in this package: interval-sandwich uniqueness, uniqueness of minimum-cardinality
completions, and counting all minimal completions. Lean elaboration and independent
kernel/comparator checking remain the next verification stage. The source and package
checks do not certify those gates.
