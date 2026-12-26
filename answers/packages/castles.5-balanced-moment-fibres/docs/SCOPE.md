# Source, selection, and remaining work

## Selection

The branch-length/support screen used `questions.tsv` at main commit
`0960bcc7ac47dc7e28b8be676aaefecac5665507`, the main-tree draft index, and all
104 pull requests visible when screening began. None of the existing PR descriptions
named `castles.5`, `burleigh2006.3`, `sayyari2016.3`, or `sayyari2016.5`.
The pre-publication refresh examined all 126 then-visible PRs and again found no
selected-question overlap. New clade-invariant and posterior-amalgamation PRs
address different models and questions.
The requested reference directory was read before packaging.

Work began with the older theoretical support questions: Burleigh et al. (2006)
on concealment-aware bootstrapping and Sayyari--Mirarab (2016) on uncertainty
and branch priors. The 2023 CASTLES expectation-sufficiency question was pursued
in parallel because it has explicit equations and a direct practical consequence.
The 2020 concordance-factor missing-data question was excluded from this batch
because the catalogue classifies it as experimental.

This is not an exhaustive priority certificate. Public literature and repository
screens did not locate the complete balanced fibre or linear-contrast classification;
independent bibliographic and mathematical review remains necessary.

## Primary sources

1. [Tabatabaee et al. (2023)](https://doi.org/10.1093/bioinformatics/btad221),
   *Phylogenomic branch length estimation using quartets*, Section 2.2 and
   Supplementary Appendix, and the identifiability question in the conclusion.
   [Open full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC10311336/).
2. [Author formula implementation](https://github.com/ytabatabaee/CASTLES/blob/53c4d8db421e5b91d952250a774ad1a4c138b009/scripts/formulas.py),
   especially `balanced_internal_formulas` and `balanced_terminal_formulas`.
   The source was inspected and the formulas were independently rederived by the
   literal Kingman-history checker. The source code is not copied into this package.
3. [Tabatabaee et al. (2025)](https://doi.org/10.1093/gbe/evaf200),
   *Species Tree Branch Length Estimation despite Incomplete Lineage Sorting,
   Duplication, and Loss*. CASTLES-Pro already replaces the Taylor approximation
   and discusses its underestimation bias. That result was not repackaged as new.

## Established

- An exact identity recovers `exp(-(s+t))` from the ten means.
- All positive balanced mean fibres have the explicit one-coordinate form in the
  paper, with uniqueness of the coordinate and an open interval through every
  positive point.
- The supplied positive pair changes the actual unrooted internal and terminal
  species lengths while retaining all ten means and topology probabilities.
- A linear contrast of the five unrooted lengths is determined on every positive
  fibre exactly when its coefficients satisfy two displayed linear equations.
- A complete population-moment inverse for the internal length is impossible.

## Formal correspondence

Every new numbered result is represented by explicit declarations in `Fibres.lean`
and `Lengths.lean`; the paper gives the principal map. The published probabilistic
moment equations are the model definitions in both documents, not arbitrary
assumptions asserting identifiability or its failure. The independent checker also
derives them from literal binary genealogies and exponential waiting-time means.
The standard continuous-mapping interpretation is explanatory background, not a
formal theorem about arbitrary empirical-statistic algorithms.

## Independent source review

A second research agent reviewed the definitions, manuscript, fibre inversion,
local positivity, swapped examples and linear-contrast proof. The review checked
the logarithm bound against the pinned Mathlib source and strengthened explicit
denominator/nonzero rewrites in the draft. A coordinating review corrected the
standalone generator's theorem-header boundary and checked the independent
coalescent-history calculations. These are mathematical and source reviews;
neither Lean elaboration nor kernel verification was performed.

## Remaining

1. Determine whether the full metric gene-tree law is identifiable in the original
   model. Equal conditional first moments do not imply equal distributions.
2. Identify a minimal extra statistic, possibly a second moment, that resolves the
   balanced fibre under explicit genericity conditions.
3. Classify the unbalanced quartet moment map and the information obtained by
   fitting overlapping quartets on larger trees.
4. Develop finite-sample inference for the identified set, including positivity
   constraints and gene-tree estimation error.
5. Run Lean, the enforcing axiom audit, Comparator/NanoDa, and independent human
   review. Those checks were deliberately not replaced by claims of verification.

No external Palomar submission has been made.

## Verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The conditional means describe a positive balanced species quartet. The ambiguity is about these length moments. Higher moments and other data can add information.
