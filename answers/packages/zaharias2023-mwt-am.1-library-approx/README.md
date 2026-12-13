# Approximation guarantees for alignment merging with backbone libraries

[Draft PDF](docs/paper.pdf) · [TeX source](docs/paper.tex) ·
[Lean draft](lean/LibraryTrace/Main.lean) ·
[Standalone Palomar metadata](lean/palomar/LibraryTrace/formalization.yaml)

Zaharias, Smirnov, and Warnow ask about constant-factor approximations for
maximum weight trace and its alignment merging version (§5, accepted manuscript
p. 11). On arbitrary nonnegative weights, treating each column of a constraint
alignment as one position of a dummy sequence gives score-preserving reductions
in both directions. [Original article](https://doi.org/10.1109/TCBB.2022.3191848)

For the weights counted from sampled backbone alignments (§2.3.1), the draft
gives two guarantees. Derandomized representative selection gets at least
\(\mathrm{OPT}/(Br^2)\) with \(B\) backbones and at most \(r\) representatives
per constraint in any one backbone, and provides a computable bound using the
actual support counts. Exact searches on marked columns get
\(\mathrm{OPT}/B\) in polynomial time when each backbone represents a bounded
number of constraints. One unrestricted backbone can encode any unweighted trace
instance. General constant-factor approximability remains open.

The standard-library checker uses exact rational expectation calculations and
compares both methods with exact global trace optima on 112 seeded nonempty
small instances.

    python3 checks/check.py

The pinned Lean and standalone Palomar package state the projection extension,
both approximation results, and the one-backbone representation theorem.
Complexity analysis and implementation are in the manuscript and checker. All
five proof obligations are explicit placeholders. Lean and Comparator
compilation are deferred.

Paul Zaharias, Vladimir Smirnov, and Tandy Warnow posed the alignment-merging
question. John Kececioglu posed the classical trace approximation question.
OpenAI Codex developed the manuscript, proofs, and draft formalization under
vltanh’s research direction.
