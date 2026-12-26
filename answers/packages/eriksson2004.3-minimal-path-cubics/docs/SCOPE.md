# Scope, literature dependencies, and review record

## Source relationship

Eriksson’s Conjecture 3 asks for a cubic degree bound and the exact number of cubic generators. The path is rooted at an endpoint, as in the serial transitions of the paper’s path example. The root has uniform weight and all vertices are observed. A fixed common scalar has no effect on this homogeneous toric kernel. [Eriksson, Conjecture 3 and Table 2](https://www.nickeriksson.com/pdf/phylogenetic-paper.pdf#page=2)

Hara–Takemura's 2011 Theorem 3.1 supplies a degree-at-most-three Markov basis for the same full observed-word model without initial parameters. Their text explicitly notes that the displayed basis need not be minimal. We use that result as background, and refine its cubic part.

The new finite argument classifies each special cubic fibre into two cliques, identifies every minimal bridge, counts independent choices, and finds when an individual bridge is forced. The polynomial identity reduces any bridge to any other bridge in its fibre modulo genuine quadrics. Its full-word ideal consequence is proved independently of the source spanning theorem.

Two literature inputs are deliberately separated:

1. **Full presentation equals full kernel.** Hara–Takemura (2011), Theorem 3.1. The Lean proposition `HaraTakemuraSpanning K L` states this equality. It occurs as a named hypothesis of `full_path_selected_eq_kernel`; it is not an axiom and is not proved by this package. The published theorem applies over a field for $L\ge2$.
2. **Ideal minimality from fibre connectivity.** The general toric fibre criterion of Diaconis–Sturmfels and its minimal-basis formulation, as in Takemura–Aoki. The paper's algebraic application uses this criterion to interpret the formal graph bridge classification as a classification of minimal binomial bases. That general equivalence and this full interpretation are outside the Lean development.

The conditional formal result is not obtained by assuming the desired selected-presentation conclusion: its hypothesis concerns the previously published **entire** sliding family, while the new theorem proves that every independent selected subfamily generates the same ideal.

## Formal boundaries

`Word L` is the actual type of binary lists of length $L+1$. `wordColumn` counts adjacent ordered state pairs. The full polynomial ring is `MvPolynomial (Word L) K`, not an abstract ring with a prescribed fibre split. The slide symbols map into that ring through actual flat and single-transition words, and the parameter maps are proved to commute.

`Mono L` records the multiplicities of the two constants and all forward single-transition words. Its fibre conditions impose the total number of words, transitions, and zero loops. The two-sided normal form is derived from those statistics. It is not an assumption in the definition of `InFibre`. `zero_up_monomial_expands` starts from arbitrary full-word exponent vectors, derives the no-reverse support restriction by nonnegativity and Finsupp induction, and tracks all relevant degree/count statistics. `word_fibre_normal_form` then gives the two forms in the original word variables. No advance support restriction is assumed. `Reversal.lean` proves the ordered-transition reversal identity for arbitrary words, transports full word exponent vectors and their transition columns, and proves the second orientation's normalization and preservation of shared-variable edges. Both orientations therefore have actual-word bridges in the formal development.

`MinimalBridges` means inclusion-minimal connectivity after adding bridge edges to the quadratic fibre graph. The paper's numbered theorem and counting corollary refer to this precise notion. An unqualified claim that the entire abstract minimal-binomial-basis theorem has been formalized would be incorrect.

The field-independent replacement identity and ideal equalities are stated over a nontrivial commutative ring where applicable. The paper's toric interpretation uses a field. The brief output-size discussion is descriptive; no formal complexity result is claimed.

## Screening and priority

The degree-(n) broom route `eriksson2004.4` was stopped on discovering PR #41 with the same result and a stronger count. No duplicate broom result is submitted here. The coordinating agent screened 267 algebraic/theoretical entries (242 not marked publication-solved) and all 52 existing PR bodies. The path problem was chosen for a short, complete refinement of a long-standing exact-minimality question.

Searches used the 2004 author paper, the 2011 journal article and author preprint, and targeted later-literature queries for cubic minimality, indispensability, and minimal Markov bases of the two-state model without initial parameters. They did not locate the full classification stated here. This is a bounded literature search, not a certification of publication priority. Hara–Takemura also gives the indispensable three-vertex move and reports four cubics for the four-vertex case. Equation (3.3) and its time reversal supply the sliding moves for the general spanning result. [Hara–Takemura, Theorem 3.1 and Example 3.1](https://www.jstage.jst.go.jp/article/jjss/41/1/41_1_033/_pdf#page=8)

## Review and reproducibility

- Independent agent source review checked the finite pair and bridge arguments and the full-word polynomial replacement. It requested the graph/ideal distinction above and a direct bridge from actual full-word exponent vectors to the compressed monomial model. That bridge was added in `WordFibres.lean`, independently re-reviewed, and extended to both orientations in `Reversal.lean`.
- Source review corrected a brittle recursive rewrite in `Words.count_two_blocks`, marked `fibreEquiv` noncomputable, verified version-specific Mathlib API names, and synchronized all independent statement headers.
- Exact Python enumeration includes original duplicate word variables; it is not limited to a quotient by equal columns.
- Pinned Lean and Mathlib built the complete project. The 33 targets use only `propext`, `Quot.sound`, and `Classical.choice`. The default Comparator accepted all targets under the Lean default kernel and NanoDa.

All automation was under the maintainer's direction. No human line-by-line proof review or source-author endorsement is claimed.

## Remaining formalization work

The paper's application to every minimal binomial generating set uses the cited general toric fibre criterion. Completing that application in Lean requires additional algebra, even if the published general criterion is provided as an explicit hypothesis. A genuine hypothesis would quantify over arbitrary finite binomial families in the actual word polynomial ring and equate binomial ideal membership with connectivity by monomial multiples of those moves; it would not mention the desired cubic count or selected bridge set.

The remaining steps are:

1. Define normalized binomial generating families, their multidegrees, and ideal irredundancy in the actual full-word polynomial ring.
2. Prove the degree bound on moves acting on a cubic, identify lower-degree connectivity with the proved quadratic components, and identify every crossing cubic with a classified bridge.
3. Prove that the lower-degree portion of an arbitrary full basis generates the lower-degree kernel ideal, including the passage from kernel polynomials to kernel binomials.
4. Extract one bridge per classified fibre from an arbitrary minimal basis, then prove all additional generators redundant.

The actual-word fibre equivalences, reversal, graph minimality, enumeration, and unconditional equality of polynomial presentations are already supplied. The full-kernel equality explicitly takes the published Hara–Takemura spanning input. A hypothesis directly equating minimal bases with bridge selections would hide the missing argument and is deliberately not used. These are remaining formalization tasks, not asserted mathematical counterexamples or unresolved parts of the paper proof.
