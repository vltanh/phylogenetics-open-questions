# Exact positive-rate Kimura mixture mimicry

**Question:** `matsen2007.1`

**Status: Claimed — existence of exact mixed branch repulsion in the edge-dependent, strictly positive-rate K3P model.**

**Formal status:** complete source-reviewed Lean proof draft, **uncompiled**.

An explicit mixture of **eight distinct component distributions on quartet
12|34** equals a **single Jukes–Cantor distribution on quartet 13|24**.
Every source edge has a K3P generator with all three mutation rates
strictly positive. Every source and target transition matrix is positive,
stochastic and invertible; all eight weights are positive. The target's
internal edge has positive finite length.

The eight-class certificate uses only rational transition matrices and
rational weights. A common JC extension of the fourth pendant edge gives
an **open one-parameter family of distinct observed distributions** with
the same exact mimicry and strict positivity.

## Exact scope and prior work

The rate generator may vary between edges. This is the unrestricted
positive-rate framework of Štefankovič–Vigoda (2007), §§1.1–1.2, cited by
Matsen–Steel (2007). Matsen–Steel's question asks about *any nontrivial
four-state model*, and does not impose a two-class limit; its formal
model definitions concern CFN, where the distinction between common and
edge-dependent generators disappears. The source-convention audit is in
`RESEARCH_LOG.md` and the paper's first section.

**A common generator across the edges of each component, or across
components, is not settled.** Nor do we determine the minimum number of
classes or the full region of mimicking parameters. Allman–Rhodes–Sullivant
(2012) already supplies the lower bound of four classes in a broader
irreducible model. Its fusion principle is also prior work; our pendant
family is an explicit application with a literal matrix and observation
bridge. Earlier K3P mixture-to-mixture nonidentifiability does not give
the single target tree constructed here.

## Certificate data

Edges 1–4 are pendant edges, and edge 5 is internal. Let

\[
A=(1/8,1/8,1/8,1/8,15/16),\qquad
B=(9/16,1/16,5/16,3/16,11/12).
\]

For each bit triple `(i,j,k)`, use weight
`w[i] * w[j] * w[k]`, where `w[0]=69/100` and `w[1]=31/100`.
Its edge kernel is `K(F[i,e], F[j,e], F[k,e])`, with `F[0]=A` and
`F[1]=B`. The three positive rates are `-log(F[bit,e])/2`.
The K3P matrix `K(a,b,c)` has nontrivial Fourier eigenvalues `ac,bc,ab`;
its entries are explicitly defined in `lean/KimuraMimic/Defs.lean`.

The target's JC fidelities are

\[
(1107/13312,\ 1591/218880,\ 533/12288,\ 7353/296000,\ 27417/35260).
\]

All roots are uniform. The theorem concerns the actual leaf marginal,
with both hidden internal labels summed out. It does not use a surrogate
model of freely chosen Fourier coordinates.

For the family, append `J(s²)` to the fourth pendant edge, with `0<s<1`.
The exact observed coordinate

\[
p_s(0000)=\frac{163169393183}{41231686041600}
+\frac{903073583427}{27487790694400000}s^2
\]

proves that different positive parameters give different observed laws.

## Paper-to-proof map

| Paper claim | Substantive declarations |
|---|---|
| Equations (1)–(6): generators, kernels, exact data, actual hidden-state sums | `Defs.lean`: `generator`, `kimura`, `jukesCantor`, `fidelity`, `targetFidelity`, `quartet12`, `quartet13` |
| Lemma 1: actual matrix exponential, positive K3P and JC rates | `Kernels.lean`: `generator_exponential`, `generator_strict`, `kimura_strictCT`, `jc_strictCT` |
| Theorem 2: literal 256-coordinate equality | `Certificate.lean`: `exact_mimicry` |
| Theorem 2: positive normalized weights, strict stochastic edges, positive generators | `weights_positive`, `weights_sum`, `source_continuous`, `target_continuous`, `source_stochastic`, `target_stochastic`, assembled in `positive_kimura_mimic` |
| Theorem 2: invertibility and positive target internal edge | `all_edges_invertible`, `target_internal_positive` |
| Theorem 2: distinct observed component laws | `components_distinct`; it uses the three displayed site coordinates |
| Lemma 3: literal pendant-edge composition and mixture equality | `Family.lean`: `quartet12_extend`, `quartet13_extend`, `common_pendant_extension` |
| Theorem 4: JC composition formulas and family admissibility | `Kernels.lean`: `kimura_mul_jc`, `jc_mul_jc`, `jc_stochastic`, `stochastic_mul`; `Family.lean`: `family_source_continuous`, `family_target_continuous`, `family_stochastic` |
| Theorem 4: exact equality and nonredundant edge parameters | `family_exact`, `family_parameter_injective` |
| Theorem 4: exact observable polynomial and distinct observed laws | `family_coordinate`, `family_observed_injective` |

The binary-product discovery paragraph explains how the data were found;
the main theorem is proved directly from the complete rational certificate.
No general product-lifting theorem is assumed or claimed as a separately
formalized result. Literature results in Section 1 are credited background,
not new theorems supplied by the package.

## Files and verification

- `docs/paper.tex` and `docs/paper.pdf`: the complete manuscript.
- `lean/KimuraMimic/`: definitions and complete substantive proof drafts.
- `lean/palomar/KimuraMimic/`: independent Challenge, Solution, Comparator
  configuration and v0.4 metadata.
- `checks/verify.py`: independent exact rational checker of the actual
  hidden-state marginal formulas.
- `checks/check_package.py`: static statement, definition, admission,
  metadata, dependency and archive checks.
- `submission/palomar-submission.zip`: the complete submission bundle,
  with payload manifest and archive SHA-256.

Checks already run:

```sh
python checks/verify.py
python lean/scripts/sync_challenge_defs.py --check
python checks/check_package.py
python checks/package.py
python checks/check_package.py --archive
```

The rational checker passes 256 literal site-pattern equalities, 256
independent Fourier cross-checks, 45 positive stochastic symmetric edge
matrices, eight distinct source laws, 768 family pattern equalities and
three checks of the exact family coordinate. The checker uses Python's
`fractions.Fraction`, not floating-point tolerances. Package validation
also uses `PyYAML` and `jsonschema`.

Source review checks the actual model, positivity assumptions, matrix
exponential, exact finite-coordinate proof, pendant composition and
observed injectivity. The coordinating agent independently recomputed the
certificate and the family polynomial. All PDF pages were visually
reviewed. **No Lean compiler, Lake build, Comparator/NanoDa run, executed
axiom audit, or Palomar upload has occurred.** Static zero-admission scans
are not kernel verification.

The draft is pinned to Lean `v4.37.0-rc1` and Mathlib commit
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The manifest's root package name
is `KimuraMimic`; all inherited dependency pins are preserved.

The following are supplied for future formal validation and **have not
been run**:

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
```

After a successful build, run `leanprover/comparator` against the provided
configuration using that project's documented CLI. Comparator is not a
Lake dependency of this package. The supplied permitted-axiom list is
policy, not a report of an executed axiom audit.

Rebuild the manuscript with `latexmk -pdf -interaction=nonstopmode
-halt-on-error paper.tex` from `docs/`, then visually inspect it and
rebuild the archive. The ZIP builder is deterministic for its current
payload and fixes entry timestamps to the research date.

## Provenance

Prepared with OpenAI ChatGPT/Codex, GPT-6 Astra Pro, under the user's
research instructions. AI agents wrote and source-reviewed the proof
draft and artifacts; no human peer-review claim is made. Layout follows
`fischer2025-perfect.3-fixing-taxon-extremum`. The primary sources and
prior-attempt exclusions are recorded in the research log.
