# Partial: quartic inversion and six stochastic JC preimages

Question **`allman2011-mixtures.1`** asks whether exactly 6, 10 or 12 biologically relevant parameter choices can yield the same two-class Jukes–Cantor distribution on one quartet topology. The original 2011 paper already exhibited 2, 4 and 8. This directory gives a proposed exact six-preimage example and a complete quartic inverse on an explicit regular stratum.

**Status: Partial.** The six-existence part is resolved by the draft. On the regular stratum the number of ordered biological preimages is at most eight, so ten and twelve are excluded there. Exceptional finite fibres remain open. The Lean proof sources are **source-reviewed, uncompiled drafts**, with no claim of kernel verification.

## Results

For split `12|34`, write `u(x,y)=(x,y,xy)` and encode the full distribution by

\[
M=pe\,u(a_1,a_2)u(a_3,a_4)^T+(1-p)f\,u(b_1,b_2)u(b_3,b_4)^T
\]

together with the three moments `X`, `Y`, `Z` in the paper. The 12 observables determine every one of the 256 Fourier coordinates.

The inverse uses one degree-at-most-four polynomial. Each nonzero representation is recovered from its ordered pair of left pendant ratios. All real roots and their pairs can therefore be inspected exactly. Positive mixing weights force the two roots to lie on opposite sides of the observable threshold `X`, reducing the maximum from twelve ordered algebraic candidates to eight biological candidates.

The exact six-preimage example is

\[
p=1/20,\qquad (a_1,a_2,a_3,a_4,e)=(1/30,1/40,2/5,1/60,1/300),
\]
\[
(b_1,b_2,b_3,b_4,f)=(1/12,1/6,1/40,3/10,2/5).
\]

Its quartic has four distinct real roots in a quadratic field. Of the six unordered root pairs, precisely three produce biological parameters. Their class swaps give exactly six ordered representations, all with factors strictly between zero and one.

The model domain follows Proposition 6 of [Allman et al. (2011)](https://doi.org/10.1109/TCBB.2010.79): `0<p<1` and all ten Fourier edge factors in `(0,1]`. Thus zero-length edges are allowed in the upper bound. Mixing weights 0 or 1 cannot add regular preimages because the displayed minor then vanishes.

## Read and reproduce

- [Paper PDF](docs/paper.pdf) and [LaTeX source](docs/paper.tex): full inverse, completeness proof, eight bound and exact six witness.
- [Research audit](RESEARCH.md): prior repository work, literature, priority choice and remaining scope.
- [Verification record](VERIFICATION.md): precise checks performed and their limits.
- [Palomar package instructions](SUBMISSION.md): Challenge, Solution, metadata, comparator and archive.

From this directory:

```sh
python3 checks/verify.py
python3 lean/scripts/check_sources.py
python3 checks/fibres.py checks/six-example.json
python3 checks/fibres.py checks/eight-published.json
```

The independent verifier uses only Python's standard library. The exact enumerator requires **SymPy 1.14.0**. It accepts rational JSON parameters or rational observations; it rejects floating-point JSON values and exceptional data. Recorded outputs are [six-result.json](checks/six-result.json) and [eight-result.json](checks/eight-result.json). The latter reproduces the already published eight-preimage example and is credited accordingly.

The algorithm works on exact population distributions. It does not fit noisy empirical coordinates, and its Python implementation has no proved bit-complexity bound. A failed algebraic sign certification raises an error rather than guessing.

## Layout

The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`: paper, substantive Lean modules, separate Palomar Challenge/Solution, comparator, metadata, and exact checks. `lean/JCFibres/Main.lean` imports the proof development. `Defs.lean` and `WitnessDefs.lean` contain only canonical definitions; the independent Challenge imports only those files.

All 23 submission statements are copied directly from the corresponding proof headers and checked for exact source equality. Only the Challenge has intentional proof holes. Lean and Mathlib are pinned to `v4.37.0-rc1`, with the full dependency manifest included. Neither Lean nor Comparator has been executed for this draft.

Prepared 29 November 2026 by an automated OpenAI Codex research workflow. No human review, original-author endorsement or external Palomar submission has occurred.
