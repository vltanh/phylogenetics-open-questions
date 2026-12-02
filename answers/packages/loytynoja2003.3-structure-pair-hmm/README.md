# Structure-state phylogenetic pair alignment

[PDF](docs/paper.pdf) · [TeX](docs/paper.tex) · [Standalone Palomar source](submission/source.tar.gz)

The draft extends a progressive phylogenetic alignment stage with structural classes on all match and gap moves. Each class has its own stationary background and evolutionary substitution process. The factorized update on a persistence-and-redraw structural chain gives exact forward, backward and Viterbi recurrences with $O(K(m+1)(n+1))$ arithmetic after the emission tables are available.

MUMMALS provides a published related implementation and alignment-quality evidence for helix, strand and coil match states. The draft adds independently parameterized single-residue emissions in the gap modes to the branch-length model of the posing paper. The method treats the child profiles at each progressive merge as given. It neither estimates class-specific matrices from biological data nor evaluates the new model's accuracy on remote homologs.

Run `python checks/verify.py` to compare 480 likelihoods and maxima and 21,384 unnormalized posterior state masses with direct path enumeration. The seven unfinished Lean statements cover match emissions, fast contractions and the path normalizer. Lean compilation and Comparator are deferred. [Credits and proof scope](docs/CREDITS.md)
