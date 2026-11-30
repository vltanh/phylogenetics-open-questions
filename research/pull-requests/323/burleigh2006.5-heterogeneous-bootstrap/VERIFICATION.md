# Verification record

## Mathematical and literature review

The authoring agent and an independent coordinating agent compared the paper's
five numbered statements and proofs with the Lean sources. The finite kernel
composition uses distributivity; the product sensitivity proof uses common
probability mass; Bernoulli profiles attain the stated bound for every prescribed
finite vector of errors, including the empty vector.

The historical resolution is credited to McCann et al. (2008) and Katz et al.
(2012), with original sections identified in `RESEARCH.md`. The product bound is
credited to Kontorovich (2012). No original-method, consistency, or coverage claim
is made. The interval is conditional on externally valid profile-error budgets.

## Executed checks

`python checks/verify.py` completed in exact rational arithmetic with seed
`20261129`:

| Independent check | Cases |
| --- | ---: |
| Direct data/kernel composition versus marginalized profiles | 64 |
| Output cells compared in those composition checks | 167 |
| Full profile enumeration versus score-vector convolution | 192 |
| Individual output support comparisons | 1,110 |
| Product total-variation comparisons | 192 |
| Bernoulli sharpness vectors, including empty and endpoint cases | 341 |
| Invalid input rejections | 4 |

These finite examples check the executable and independently exercise the
identities. They are not a substitute for universal mathematical proofs.

The synthetic example produced baseline support `4/9`, `11/24`, `7/72`, specified
sensitivity radius `89/320`, and alternative support `53/160`, `17/32`, `11/80`.
The actual marginal distances are `1/20`, `1/8`, `1/12`, with product bound
`457/1920`. Its largest score frontier contains twelve states.

`sync_targets.py --check` compares all thirteen Challenge and Solution theorem
types and all twelve canonical definitions with generated literal copies, and
scans all five implementation modules for admissions, custom axioms, and
`native_decide`. Metadata validates against the bundled official v0.4 schema.
`package.py --check` also compares the metadata and Comparator target lists and
checks the deterministic archive, source manifest, and archive checksum.

The PDF was built twice with pdfLaTeX to resolve references; its rendered pages
were visually reviewed for margins, formulas, tables, bibliography, and clipping.
No unresolved references or overfull boxes remained in the final build log.

## Formal boundary

The exact reference Mathlib source at revision
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8` was inspected for the finite-product and
finite-sum APIs used by the proofs, including `Fintype.prod_sum` and
`Finset.prod_le_prod₀`. Module-local `Classical.dec` instances are installed before
definition and theorem-type elaboration so finite dependent product spaces have
the required decidable index equality. The source review found no mathematical gap.

**No Lean compilation or kernel checking was performed.** No executed axiom
audit, Comparator run, NanoDa run, human peer review, or Palomar submission is
claimed. The complete source proofs may still require elaboration fixes when
compiled. The Challenge's thirteen proof holes are intentional submission
targets; they are not imported by the Solution or the prospective axiom audit.

The formalized objects are arbitrary finite laws and kernels. The draft does not
formalize upstream phylogenetic software, continuous substitution processes,
biological independence, or correctness of the Python implementation. Exact
program checks and formal finite-law statements are separate verification layers.
