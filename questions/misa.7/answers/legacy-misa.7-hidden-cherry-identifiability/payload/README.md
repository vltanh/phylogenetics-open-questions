# Identifying hidden cherries in MISA from six reference distances

Research draft for catalogue question **misa.7** (Balaban–Mirarab, 2020).

**Result.** In the authors’ nonlinear mixture equation (4), a hidden cherry at a known attachment point is determined, up to exchanging its two constituents, by observations at **min(k+1, 6) distinct reference distances** whenever the k-mer length k is at least 2. The number of reference leaves by itself cannot guarantee identifiability: for every positive k and every positive reference count, different positive-length cherries can have the same observation vector, even with their mutual constituent distance fixed and inside the source model’s divergence bound.

This resolves a substantial subclass of the identifiability question. Unknown attachment points, noncherry placements, a sharp minimum sample count, and stable inference from noisy data remain open.

## Deliverables

| Item | Location |
| --- | --- |
| Five-page draft paper | [PDF](docs/paper.pdf), [LaTeX](docs/paper.tex) |
| Selection and exclusions | [SELECTION.md](docs/SELECTION.md) |
| Source, literature, and verification audit | [AUDIT.md](docs/AUDIT.md) |
| Exact interpolation and inverse prototype | [recover.py](checks/recover.py) |
| Reproducible mathematical checks | [verify.py](checks/verify.py), [results.json](checks/results.json) |
| Lean library | [lean/MisaCherry](lean/MisaCherry) |
| Independent Palomar statements | [Challenge.lean](lean/palomar/MisaCherry/Challenge.lean) |
| Matching proof targets | [Solution.lean](lean/palomar/MisaCherry/Solution.lean) |
| Submission metadata/configuration | [formalization.yaml](lean/palomar/MisaCherry/formalization.yaml), [comparator.json](lean/palomar/MisaCherry/comparator.json) |
| Source package and checksums | [submission.tar.gz](submission.tar.gz), [SHA256SUMS](SHA256SUMS) |

## Mathematical boundary

Let the reference’s distance from the known attachment point be r, the common cherry stem be t, and the two pendants be α and β. Put u = exp(−4t/3), a = exp(−4α/3), b = exp(−4β/3), and z = exp(−4r/3). The powered observation is

\[
P(z)=\frac{2\bigl((1+3uaz)^k+(1+3ubz)^k-(1+3uabz)^k\bigr)}
{3\cdot4^k-(1+3ab)^k}.
\]

The positive result holds for all 0 < u,a,b ≤ 1, so it covers all finite nonnegative cherry lengths. Our counterexamples have every relevant branch length strictly positive and satisfy r+t+α+β < 1, equivalently d_A+d_B+d_AB < 2.

The constant, linear, and quadratic coefficients of P determine the pendant product, common stem, and unordered pendants by explicit formulas. A Rolle induction shows that a sum of n translated powers with nonnegative slopes is determined by n positive samples; the difference of two cherry responses has six terms. This gives the six-reference bound without a restriction on k. The elementary polynomial bound supplies k+1 when smaller.

The **constructive prototype uses k+1 distinct reference distances**, exact rational Newton interpolation in O(k²) field operations, and high-precision evaluation of the inverse. That arithmetic count excludes bit complexity and root-evaluation cost. The six-reference theorem establishes uniqueness; this package does not provide a certified six-point numerical solver or a noise-stability theorem.

The negative construction uses references at one common radius, realizable by a positive equal-arm star. Thus reference geometry matters. It does not show generic nonidentifiability. At k=1 there is a stronger explicit pair whose responses agree at every radius.

## Verification status

**Source-reviewed Lean draft; no compilation, kernel check, axiom-audit execution, or Palomar/NanoDa execution has been performed.** “Ready for submission” describes the packaged inputs, not an accepted or verified Palomar result. No submission has been made.

- **414 reproducible mathematical checks pass.** They cover exact rational interpolation, held-out observations, inverse recovery, the original JC distance formula, collision brackets for k=1 through 64, divergence constraints, distance separation, and the quotient derivative.
- **24 Challenge/Solution statement types and all shared definitions match textually.** The Challenge imports only Mathlib; its 24 intentional proof placeholders are isolated from the proof library and Solution. Those sources contain no `sorry`, `admit`, custom `axiom`, or `unsafe` declaration.
- **Metadata validates against the formalization.yaml v0.4 schema.** Every target is included in its alignment table.
- **An enforcing axiom audit is provided.** It imports every library module with proof visibility and rejects dependencies outside `propext`, `Quot.sound`, and `Classical.choice`. It has not been run.
- **Lean and Mathlib are pinned** to Lean v4.37.0-rc1 and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` through the toolchain and manifest.
- **The PDF was built and all five pages inspected.** The declaration table and mathematical displays were checked after rendering.

The formal model uses explicit real-valued path-length coordinates. It does not encode a tree graph or a graph parser. The Python algorithm and its operation count are not extracted from Lean. The paper states these same limits.

## Reproduce the source checks

From this directory, using Python 3.10 or later:

```sh
python3 checks/verify.py
python3 checks/recover.py
python3 checks/check_sources.py
python3 lean/scripts/sync_challenge.py --check
```

The mathematical checks and prototype use only the standard library. Optional schema validation requires PyYAML and jsonschema plus a local copy of the official v0.4 schema:

```sh
python3 checks/check_sources.py --schema /path/to/v0.4.schema.json
```

To rebuild the PDF, run `pdflatex -halt-on-error paper.tex` twice from `docs/`. To regenerate the source archive after intentional changes:

```sh
python3 checks/package.py
```

## Later Lean and Palomar validation

These commands are instructions for a subsequent validation run; they were **not run** for this draft:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

Use `lean/palomar/MisaCherry/comparator.json` with Palomar’s Comparator/NanoDa workflow. The Challenge and Solution are deliberately separate environments: the Challenge copies the common definitions and imports no project proof module. Do not import both modules into one Lean file. If a source theorem changes, regenerate the standalone statements with `python3 lean/scripts/sync_challenge.py --write` from the question directory, review the change, and repeat the source checks.

## Sources and credit

Balaban and Mirarab, [*Phylogenetic double placement of mixed samples*](https://doi.org/10.1093/bioinformatics/btaa489), Bioinformatics 36 (2020), i335–i343, supply the mixture equation and open question. Their practical search omits hidden cherries; the mathematical model permits them.

Arasti et al., [*Deconvolving phylogenetic distance mixtures*](https://doi.org/10.64898/2026.01.18.700179), 2026 preprint, studies a different weighted arithmetic mixture of distances. Its terminal-length ambiguity does not settle the nonlinear source model used here. The bounded primary-source search found no matching hidden-cherry theorem, but does not certify novelty.

The-Anh Vu-Le directed the work. OpenAI Codex research agents developed the arguments, drafted and reviewed the Lean source, and prepared the paper and checks. The proof uses classical binomial expansion, polynomial interpolation, Rolle’s theorem, and the intermediate value theorem through Mathlib. No independent human review is claimed.
