# Selection and research checkpoint

## Selection

Question `matsen2008.4` dates to 2008 and asks for identifiability of clocklike two-class phylogenetic mixtures. The source reduces the remaining topological ambiguity to two six-taxon tree pairs. A practical separating certificate for that exceptional pair is therefore a useful advance even when the full question remains open.

The repository and all-state PR searches found no prior overlapping PR for this question ID. Previously worked `allman2010.3` (PRs #10/#16) and `durden2019.3` (PR #27) were excluded. A brief symbolic exploration of `allman2010.1` yielded no new topology theorem and was parked; no result from it is claimed here.

## Sources and novelty boundary

- Matsen, Mossel and Steel, *Mixed-up Trees: the Structure of Phylogenetic Mixtures* (2008), Section 3.2.1 and Theorem 28, DOI https://doi.org/10.1007/s11538-007-9293-y. Author PDF: https://matsen.fhcrc.org/papers/matsen2008mixed.pdf.
- Hollering and Sullivant, *Identifiability in phylogenetics using algebraic matroids* (2021), DOI https://doi.org/10.1016/j.jsc.2020.04.012, arXiv https://arxiv.org/abs/1909.13754. This already establishes generic two-tree CFN topology identifiability for at least six leaves.
- Allman, Petrovic, Rhodes and Sullivant, *Identifiability of two-tree mixtures for group-based models* (2011), DOI https://doi.org/10.1109/TCBB.2010.79, for related group-based mixture results.

The new claimed content is uniform separation of every positive central-root source from all positive clock competitors on the crossed pair, using eleven observable moments, with an explicit strict error radius. The generic theorem, Fourier interpretation, and split-union reduction are credited background. Targeted primary-source searches did not locate this certificate; exhaustive publication priority is not certified.

## Established

- Strict minima of two ultrametric mixture vectors force two distinct peak types.
- A four-moment score identifies their pairing.
- Four concrete CFN quartet product identities turn the wrong pairing into a contradiction with a cross-moment inequality, without classifying competitor root positions.
- Every positive central-root source on the original pair satisfies all certificate inequalities.
- Six pairwise gaps and the four-term score yield a deterministic error radius.
- Exact enumeration independently checks the parity model against an edge-flip probability law and exercises every edge/vertex competitor root placement.

## Remains open

Arbitrary source roots, additional rate variation inside a class, general reversible substitution models, and a complete reconstruction algorithm for arbitrary taxon sets remain outside the proved result. Within-class rate mixtures destroy the even-even moment factorization in general; an exact counterexample is included in the check script.

Exploratory component-parameter reconstruction was not promoted to a theorem or a formal target. The finished package is restricted to the independently reviewed exclusion certificate and its robustness statement. Failure to pass the certificate is inconclusive.

This checkpoint ends the present proof attempt at a substantive, reviewable result. No unproved broader claim is included in the paper or Palomar targets.
