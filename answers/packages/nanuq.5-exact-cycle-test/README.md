# An exact finite-count test for a quartet three-cycle

The proposed NANUQ test compares the observed counts of the three gene quartet topologies with the concordance-factor model for a quartet three-cycle with two descendants of its hybrid node. The model consists of three truncated segments intersecting at the star. Its null differs from both the three-spoke tree model and the full equality-line cut model. Baños established the attainable open segments. The draft gives an alternate derivation for an isolated three-cycle with positive finite branch lengths and calibrates the test over the closure of those segments. [Baños, Proposition 7, p. 520](https://doi.org/10.1007/s11538-018-0485-4)

The draft gives an exact likelihood-ratio p-value as the maximum of one Bernstein tail polynomial. The reference implementation returns a certified rational bracket, and rejects only when its upper endpoint is at most the specified level. A tight rejection threshold or computation budget may leave the decision unresolved. A fixed-size analysis can reuse the count powers and binomial prefix sums across quartets. The paper also gives a finite power bound and explains why a compatible single-quartet vector generally cannot identify the cycle type.

Run these commands from this package.

    python3 cycle_test.py 40 40 0 --alpha 1/20
    python3 checks/verify.py

The command accepts three nonnegative integer counts having positive sum. The default floor is one sixth. Supply a floor of zero for the cut-equality null or one third for the tree null. This package calibrates independent resolved gene quartet counts at one fixed set of taxa. Its tests use exact rational arithmetic and do not require an external library. No integration into NANUQ or MSCquartets was made.

- [Draft paper in PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Pinned Lean draft](LEAN.md)
- [Standalone Palomar archive](palomar-source.zip) and [SHA-256 checksum](palomar-source.zip.sha256)

Elizabeth S. Allman, Hector Baños and John A. Rhodes posed the question. The-Anh Vu-Le directed the research. OpenAI Codex drafted the proofs, exact checks and Lean statements. A separate Codex agent reviewed the proofs.
