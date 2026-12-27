module

public import SelectiveQuartets.Witness
public import SelectiveQuartets.Rare
public import SelectiveQuartets.Ball
public import SelectiveQuartets.Edge

set_option autoImplicit false

@[expose] public noncomputable section

open SelectiveQuartets Finset
open scoped Classical

namespace SelectiveQuartetsResults

/-- `prop:bias` Weighted mass of the selected guide. -/
theorem witness_selection :
    (∑ x ∈ Finset.range 13, ∑ y ∈ (Finset.range (13 - x)).filter (witnessGuide x),
         witnessWeight x y) = 29686272 := by
  exact SelectiveQuartetsProof.witness_selection

/-- `prop:bias` Weighted mass of selection and rejection. -/
theorem witness_rejection :
    (∑ x ∈ Finset.range 13,
        ∑ y ∈ (Finset.range (13 - x)).filter (fun y =>
          witnessGuide x y ∧ equalityRejectsAtFivePercent x y), witnessWeight x y) = 3784704 := by
  exact SelectiveQuartetsProof.witness_rejection

/-- `prop:rare` Second moment of the fair minor contrast. -/
theorem fair_second_moment (n : ℕ) :
    (∑ i ∈ range (n + 1), (n.choose i : ℝ) * (2 * (i : ℝ) - n) ^ 2) =
      (n : ℝ) * 2 ^ n := by
  exact SelectiveQuartetsProof.fair_second_moment n

/-- `prop:rare` Uniform bound on the ordinary tail whenever the edge is selected. -/
theorem selected_edge_bias (x y z : ℕ) (hs : 3 * x + y + 5 * z ≤ x + 3 * y)
    (hn : 0 < x + y + z) :
    (∑ i ∈ (range (y + z + 1)).filter
       (fun i : ℕ => |(y : ℝ) - z| ≤ |2 * (i : ℝ) - (y + z : ℕ)|), ((y + z).choose i : ℝ)) /
        2 ^ (y + z) ≤ 49 / (9 * ((x + y + z : ℕ) : ℝ)) := by
  exact SelectiveQuartetsProof.selected_edge_bias x y z hs hn

/-- `prop:msc` Sorted samples weighted by their number of orderings. -/
theorem edge_census :
    census = 7011 + 5880 * 100000 + 510 * 100000^2 +
      100000^5 * (243 + 216 * 100000 + 54 * 100000^2) := by
  exact SelectiveQuartetsProof.edge_census

/-- `prop:msc` Tree mass ratio and target quartet probabilities. -/
theorem star_parameters (q : ℝ) (hq : 0 < q) (hsmall : q ≤ 5/8) :
    let h := 5/q - 4
    4 ≤ h ∧ q/15 + (1-q)/3 = h*(q/15) ∧ (h+4)*(q/15) = 1/3 := by
  exact SelectiveQuartetsProof.star_parameters q hq hsmall

/-- `prop:msc` Excess conditional rejection across an interval of branch lengths. -/
theorem coalescent_inflation (h : ℝ) (hh : 4 ≤ h) :
    1 / 20 < (243 + 216*h + 54*h^2) / (7011 + 5880*h + 510*h^2) := by
  exact SelectiveQuartetsProof.coalescent_inflation h hh

/-- `thm:local` Priority constraints on the other splits. -/
theorem selection_window (x : Fin 3 → ℕ) (g j k : Fin 3)
    (hgj : g ≠ j) (hgk : g ≠ k) (hjk : j ≠ k) :
    selects x g ↔ x j + priority j g ≤ x g ∧ x k + priority k g ≤ x g := by
  exact SelectiveQuartetsProof.selection_window x g j k hgj hgk hjk

/-- `thm:local` Calibration of an inclusive tail after restriction. -/
theorem discrete_conditional_calibration {A : Type*} [Fintype A]
    (ν : A → ℝ) (stat : A → ℝ) (retained : Finset A) (α : ℝ)
    (hν : ∀ x, 0 ≤ ν x) (hmass : 0 < ∑ x ∈ retained, ν x) (hα : 0 ≤ α) :
    (∑ x ∈ retained.filter (fun z => fairTail ν stat retained z ≤ α), ν x) ≤
      α * (∑ x ∈ retained, ν x) := by
  exact SelectiveQuartetsProof.discrete_conditional_calibration ν stat retained α hν hmass hα

/-- `thm:local` The boundary law dominates lower tails after weighting. -/
theorem selected_order_monotone (n : ℕ) (w : ℕ → ℝ) (p : ℝ) (t : ℕ)
    (hw : ∀ r, 0 ≤ w r) (hp : 1 / 3 ≤ p) (hmax : p ≤ 1)
    (hbase : 0 < ∑ r ∈ Finset.range (n + 1), orderedMass n r (1 / 3) (w r))
    (hactual : 0 < ∑ r ∈ Finset.range (n + 1), orderedMass n r p (w r)) :
    (∑ r ∈ (Finset.range (n + 1)).filter (fun r => r ≤ t), orderedMass n r p (w r)) /
      (∑ r ∈ Finset.range (n + 1), orderedMass n r p (w r)) ≤
    (∑ r ∈ (Finset.range (n + 1)).filter (fun r => r ≤ t),
        orderedMass n r (1 / 3) (w r)) /
      (∑ r ∈ Finset.range (n + 1), orderedMass n r (1 / 3) (w r)) := by
  exact SelectiveQuartetsProof.selected_order_monotone n w p t hw hp hmax hbase hactual

/-- `thm:criterion` Each possible row satisfies the quartet null. -/
theorem row_null {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (star : Bool)
    (r : ChoiceRow A B C) : quartetNull star (rowMass star r) := by
  exact SelectiveQuartetsProof.row_null star r

/-- `thm:criterion` Decomposition of each null law over possible rows. -/
theorem row_decomposition {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (star : Bool) (q : Observation A B C → ℝ) (hq : quartetNull star q)
    (x : Observation A B C) :
    q x = ∑ r, rowCoeff q r * rowMass star r x := by
  exact SelectiveQuartetsProof.row_decomposition star q hq x

/-- `thm:criterion` Exact test of all independent null weights by component comparison. -/
theorem component_criterion {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {n : ℕ}
    (star : Bool) (R E : Finset (Fin n → Observation A B C)) (α : ℝ) :
    (∀ q : Fin n → Observation A B C → ℝ, (∀ i, quartetNull star (q i)) →
       (∑ x ∈ R, productMass q x) ≤ α * ∑ x ∈ E, productMass q x) ↔
    (∀ r, (∑ x ∈ R, component star r x) ≤ α * ∑ x ∈ E, component star r x) := by
  exact SelectiveQuartetsProof.component_criterion star R E α

/-- `thm:conditional` Selective tail bound for any retained set of full records. -/
theorem selective_calibration {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {n : ℕ}
    (star : Bool) (stat : (Fin n → Observation A B C) → ℝ)
    (E : Finset (Fin n → Observation A B C)) (α : ℝ) (hα : 0 ≤ α)
    (q : Fin n → Observation A B C → ℝ) (hq : ∀ i, quartetNull star (q i)) :
    (∑ x ∈ E.filter (fun x => selectiveTail star stat E x ≤ α), productMass q x) ≤
      α * ∑ x ∈ E, productMass q x := by
  exact SelectiveQuartetsProof.selective_calibration star stat E α hα q hq

/-- `prop:ball` Projection of component mass to a word of three labels. -/
theorem label_expansion {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {n : ℕ}
    (star : Bool) (r : Fin n → ChoiceRow A B C)
    (hr : ∀ i, (r i).isLeft = true → star = false) (z : Fin n → Fin 3) :
    (∑ y ∈ univ.filter (fun y => labels y = z), component star r y) =
      wordMass (fun i => (r i).isLeft) z := by
  exact SelectiveQuartetsProof.label_expansion star r hr z

/-- `prop:ball` Safe replacement bound for any statistic of the label word. -/
theorem ball_certificate {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {n : ℕ}
    (star : Bool) (T : (Fin n → Fin 3) → ℝ) (E : Finset (Fin n → Observation A B C))
    (x : Fin n → Observation A B C) (h : ℕ) (safe : ∀ y, changes x y ≤ h → y ∈ E)
    (u : ℝ) (hu : 0 ≤ u) (cert : ∀ F : Fin n → Bool, compatible star (labels x) F →
      (∑ z ∈ univ.filter (fun z => T (labels x) ≤ T z), wordMass F z) ≤
        u * (∑ z ∈ univ.filter (fun z => changes (labels x) z ≤ h), wordMass F z)) :
    selectiveTail star (fun y => T (labels y)) E x ≤ u := by
  exact SelectiveQuartetsProof.ball_certificate star T E x h safe u hu cert

/-- `prop:ball` Score margins imply stability under locus replacements. -/
theorem protected_comparisons {n : ℕ} {A : Type} [DecidableEq A] {J : Type}
    (d : J → A → ℝ) (L : J → ℝ) (hl : ∀ j, 0 ≤ L j) (bound : ∀ j z, |d j z| ≤ L j)
    (x : Fin n → A) (h : ℕ) (margin : ∀ j, 2 * L j * h < ∑ i, d j (x i))
    (y : Fin n → A) (hy : changes x y ≤ h) (j : J) :
    0 < ∑ i, d j (y i) := by
  exact SelectiveQuartetsProof.protected_comparisons d L hl bound x h margin y hy j

/-- `thm:gaussian` Comparison inequalities restricted to a line. -/
theorem score_slice_iff {d : ℕ} (margin slope : Fin d → ℝ) (seen proposed : ℝ) :
    scoreSlice margin slope seen proposed ↔ scoreBounds margin slope seen proposed := by
  exact SelectiveQuartetsProof.score_slice_iff margin slope seen proposed

/-- `prop:simul` Union bound for a weighted fixed family. -/
theorem weighted_simultaneous {J Ω : Type*} [Fintype J] [Fintype Ω]
    (μ : Ω → ℝ) (nulls : Finset J) (p : J → Ω → ℝ) (w : J → ℝ) (α : ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hα : 0 ≤ α) (hw : ∀ j, 0 ≤ w j)
    (hwSum : ∑ j ∈ nulls, w j ≤ 1)
    (hp : ∀ j ∈ nulls,
      (∑ x ∈ Finset.univ.filter (fun x => p j x ≤ α * w j), μ x) ≤ α * w j) :
    (∑ x ∈ Finset.univ.filter (fun x => ∃ j ∈ nulls, p j x ≤ α * w j), μ x) ≤ α := by
  exact SelectiveQuartetsProof.weighted_simultaneous μ nulls p w α hμ hα hw hwSum hp

end SelectiveQuartetsResults
