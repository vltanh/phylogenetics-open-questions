# Computing null tails for normalized gapped alignment

For the significance question `eddy2008.7`, the model conditions the profile alternative and iid background on the observed target length. [Eddy, Discussion p. 12](https://doi.org/10.1371/journal.pcbi.1000069)

For Viterbi, a score-augmented finite automaton and a binary encoding of the rational null turn the tail into a distinct-word count. Published randomized automaton counting gives a polynomial-time relative approximation for lattice scores, even for arbitrarily rare events and exponentially many paths per word. Rational off-lattice scores get a confidence interval at a prescribed score resolution. An exact path-incidence sampler has an explicit sample budget when the likelihood envelope bounds the number of high-scoring paths. Exact-score rechecking and thinning also give an exact conditional tail sampler across rounding ties, with an instance-dependent expected trial count. [Automaton counting](https://doi.org/10.1145/3477045) · [Faster automaton counting](https://doi.org/10.1145/3725253) · [Union incidence sampling](https://doi.org/10.1016/0196-6774(89)90038-2)

For Forward, ordered match/delete profiles encode satisfaction of a 3-CNF at a fixed target length. The reduction gives NP-completeness of deciding whether a tail is nonempty and counting hardness for its probability. Positive emissions, an odds margin, glocal flanks and positive transition perturbations preserve the result. A relative approximation on all such profiles would imply NP=RP, even with a promised positive tail. This specialises earlier general HMM consensus hardness to a normalized gapped architecture and gives a reduction for the count of words. [General HMM consensus hardness](https://doi.org/10.1016/S0022-0000(02)00009-0)

Webber and Barton fit empirical global alignment distributions. Kann et al. approximate semi-global tails using independent alignments and diagonals. Newberg uses importance sampling for gapped alignment. Around the repository, #1348 studies example-specific limiting laws and #1351 gives deterministic finite-score certificates at fixed state dimension. The paper gives a finite relative estimator with growing state dimension and a Forward worst-case boundary. Uniform polynomial overhead for exact off-lattice Viterbi significance and practical performance on full-sized profiles remain open. [Webber and Barton](https://doi.org/10.1093/bioinformatics/17.12.1158) · [Kann et al.](https://doi.org/10.1093/nar/gkm414) · [Newberg](https://doi.org/10.1089/cmb.2008.0125) · [Global and glocal limits #1348](https://github.com/vltanh/phylogenetics-open-questions/pull/1348) · [Finite tails #1351](https://github.com/vltanh/phylogenetics-open-questions/pull/1351)

## Evidence

- [TeX](docs/paper.tex) and [PDF](docs/paper.pdf).
- [Exact path sampler](checks/calibrate.py) and [finite verifier](checks/verify.py). The verifier uses independent rational recursions for ordered match/delete profiles and tests the lattice and rounded threshold events, weighted binary counts, and incidence estimators. Run the verifier with Python 3.10 or newer.
- [Lean definitions](lean/GappedTails/Defs.lean), [proofs](lean/GappedTails/Main.lean) and [Solution](lean/palomar/GappedTails/Solution.lean).
- [Standalone source archive](submission/palomar-submission.tar.gz) with pinned Lean and Mathlib. Verify from `submission/` with `sha256sum -c SHA256SUMS`.

## Verification

The finite identities and inequalities are AI reviewed and Lean verified. The formal results include the lattice comparison, word-count identity, accumulated rounding error, incidence estimates, exact thinning, clause construction, global and glocal score margins and a perturbation estimate under length conditioning. The manuscript uses these facts together with external automaton counting and complexity results.

Run the local checks from the package directory.

```sh
python3 checks/verify.py
python3 checks/sync_palomar.py --check
cd lean
lake exe cache get
lake build
lake env lean scripts/AuditAll.lean
```

The Challenge contains the shared definitions and intentional proof placeholders. The Solution imports the proof library. The audit rejects dependencies beyond `propext`, `Classical.choice` and `Quot.sound`. Comparator and NanoDa require separate execution.

Sean R. Eddy posed the question and gave the score and length conventions. The-Anh Vu-Le directed the research. OpenAI Codex derived the profile constructions and drafted the paper, sampler, checks and Lean statements.
