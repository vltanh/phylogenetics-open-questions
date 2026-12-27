# Exact prior sensitivity from three-species gene-tree counts

Draft partial answer to [`carstens2007.6`](../../../questions/carstens2007.6.json).
With independent observed gene-tree topologies from three species, a uniform
species-topology prior and any common internal-length prior with interior
mass give the same maximum-posterior topology decision. The draft gives
its exact finite-sample accuracy, a sharp endpoint certificate for
unequal topology priors, and a beta-mixture calculation for the branch.

With topology weights `(3/5, 1/5, 1/5)`, replacing a short-branch beta prior
with a long-branch beta prior changes one-locus accuracy from zero to two
thirds at a fixed truth. BPP and *BEAST published results are recorded
separately. The draft concerns exact gene topology observations and the
identifiable internal length in coalescent units. Full-sequence and
larger species-tree prior effects remain outside its scope.

- [Draft PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source audit](docs/SOURCES.md) and [credits](docs/CREDITS.md)
- [Pinned Lean and standalone Palomar source](SUBMISSION.md)

Run `python3 checks/verify.py` to check the exact rational results. Eight
Lean proofs remain unfinished. Lean and Comparator compilation were
deferred.
