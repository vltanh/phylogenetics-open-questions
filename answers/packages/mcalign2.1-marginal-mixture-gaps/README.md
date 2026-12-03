# Mixture gaps and exact displayed-alignment decoding in MCALIGN2

For `mcalign2.1`, the draft retains MCALIGN2's two gap orientations and its separately fitted short-length probabilities. Each tail component uses a duplicate gap state. A completed gap uses the duration mass, while a terminal gap uses the duration survival probability and the common End hazard.

- The forward score is exact in time quadratic in the sequence lengths for a fixed number of components and head lengths.
- The most probable displayed alignment sums over a run's component labels before comparing possible homology paths. A positive mixture tail has a convex log weight, so an ordered envelope yields exact traceback with logarithmic amortized work per gap start after tabulating durations.
- A finite set of continuation moments determines every observable gap factor for a specified pair of sequence lengths. Gaussian quadrature gives a finite exact representation, even when the original length law mixes continuously over continuation probabilities.

[Draft paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Lean map](docs/theorem-map.tsv) · [Pinned Palomar archive](submission/palomar-submission.tar.gz)

## Source and earlier methods

MCALIGN2 Figure 1 and Implementation p. 5 give the original gap hazards, the prohibition on consecutive opposite gaps, and the state-duplication proposal. Page 6 describes its fixed-time optimum inside an approximate integration over divergence. The draft solves that inner problem and uses an explicit common End hazard. [MCALIGN2](https://doi.org/10.1186/1471-2105-7-292)

ProbCons-ext duplicated its insertion states. Pecan's double-affine nucleotide model supplied a related empirical comparison. Bradley and Holmes described mixture transducers, and Miller and Myers established candidate lists for concave alignment penalties. The nearby PR #1250 concerns the distinct Long Indel chop-zone problem. The exact MCALIGN2 ID and terms for gap mixtures and decoding were checked in repository and all-state PR searches. [ProbCons](https://doi.org/10.1101/gr.2821705) · [Pecan, Table 4](https://doi.org/10.1101/gr.076554.108) · [Transducers](https://doi.org/10.1093/bioinformatics/btm402) · [Miller and Myers](https://doi.org/10.1016/S0092-8240(88)80016-8) · [PR #1250](https://github.com/vltanh/phylogenetics-open-questions/pull/1250)

## Reproduce

```sh
python3 -B checks/mixture.py checks/counterexample.json
python3 -B checks/verify.py
```

The CLI uses rational opening, continuation and End probabilities and explicit match emission ratios. It returns the exact background-normalized forward and MAP weights and the displayed path, with `M` for a match, `X` for a gap consuming the first input and `Y` for a gap consuming the second. The implementation accepts explicitly supplied rational components. The paper also gives the finite moment theorem for general mixing measures.

The checker enumerates 2,674 displayed alignments over 252 input/model cases and verifies 2,158 tail queries independently. The synthetic fixture returns `MMMX` after marginalization, whereas the unique best hidden-state path displays `MMXM`. It also verifies finite observation equivalence for the uniform continuation law and its two-node quadrature.

Continuous divergence-time integration, component fitting and biological benchmarks remain open. The Lean project pins `leanprover/lean4:v4.37.0-rc1` and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, with eight unfinished proofs. Lean and Comparator execution were deferred.

Jun Wang, Peter D. Keightley and Toby Johnson posed the question. The-Anh Vu-Le directed the research. OpenAI Codex developed the draft, prototype, checks and Lean statements.
