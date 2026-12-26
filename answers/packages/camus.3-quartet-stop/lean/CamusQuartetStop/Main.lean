module
public import CamusQuartetStop.Inference
public import CamusQuartetStop.Alignment
public import CamusQuartetStop.Monitoring
public import CamusQuartetStop.Feasible
public import CamusQuartetStop.Grafts
public import CamusQuartetStop.Sample
public import CamusQuartetStop.Cover
public import CamusQuartetStop.Mixture
public import CamusQuartetStop.Plateau
public import CamusQuartetStop.Distance
import Mathlib.Tactic
@[expose] public noncomputable section
namespace CamusQuartetStop
open Finset Filter
open scoped Classical


theorem radiusLevel (m ℓ : ℕ) (hm : 0 < m) (hℓ : 0 < ℓ)
    (α : ℝ) (ha : 0 < α) (ha' : α < 1) :
    0 < radius m ℓ α ∧ 6 * (m : ℝ) * Real.exp (-(ℓ : ℝ) * radius m ℓ α ^ 2 / 2) = α := by
  have hl : (0 : ℝ) < ℓ := by positivity
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h : 1 < 6 * (m : ℝ) / α := by
    rw [lt_div_iff₀ ha]
    linarith
  have lg := Real.log_pos h
  unfold radius
  constructor
  · positivity
  · rw [Real.sq_sqrt (by positivity)]
    rw [show -(ℓ : ℝ) * (2 / ℓ * Real.log (6 * (m : ℝ) / α)) / 2 =
          -Real.log (6 * (m : ℝ) / α) by field_simp]
    rw [Real.exp_neg,Real.exp_log (by positivity)]
    field_simp

private lemma excessNonneg (t : Resolution → ℝ) (q : Resolution) : 0 ≤ excess t q := by
  unfold excess
  fin_cases q <;> simp

private lemma comp (P B : Prop) [Decidable P] [Decidable B] (m : ℝ) (hm : 0 ≤ m)
    (ok : ¬ B → P) : (if P then 0 else m) ≤ if B then m else 0 := by
  by_cases h : B
  · rw [ite_eq_left h]
    split
    · exact hm
    · exact le_rfl
  · rw [ite_eq_right h,ite_eq_left (ok h)]

theorem confidence {A E : Type*} [Fintype A] [DecidableEq E] {ℓ : ℕ}
    (law : Fin ℓ → (A → Resolution) → ℝ) (truth : A → Resolution → ℝ)
    (hlaw : ∀ j, isLaw (law j)) (htruth : ∀ a, isLaw (truth a))
    (hm : 0 < Fintype.card A) (hℓ : 0 < ℓ)
    (α η : ℝ) (ha : 0 < α) (ha' : α < 1) (hη : 0 ≤ η)
    (herror : ∀ j a q r,
      |countGapMean (law j) a q r - (truth a q - truth a r)| ≤ 2 * η)
    (edges : Finset E) (compatible : Finset E → Prop) [DecidablePred compatible]
    (gain : E → Finset (A × Resolution)) (outside witness : Finset (A × Resolution))
    (F : Finset E) (he : compatible ∅) (hF : F ⊆ edges) (hc : compatible F)
    (hcov : covers gain F (population outside truth)) (hw : witness ⊆ outside)
    (hstrong : ∀ z ∈ witness, 2 * radius (Fintype.card A) ℓ α + 4 * η < excess (truth z.1) z.2)
    (hdis : ∀ z ∈ witness, ∀ u ∈ witness, z ≠ u →
      Disjoint (support edges gain z) (support edges gain u)) :
    (∑ x : Fin ℓ → A → Resolution,
      if bracket edges compatible gain
        (observed outside x (radius (Fintype.card A) ℓ α + 2 * η))
        (population outside truth) witness.card F.card
      then 0 else ∏ j, law j (x j)) ≤ α := by
  let ε := radius (Fintype.card A) ℓ α
  obtain ⟨hε,eq⟩ := radiusLevel _ _ hm hℓ α ha ha'
  have fail := simultaneous_filter law truth hlaw htruth hℓ ε η hε hη herror
  refine le_trans ?_ (fail.trans_eq eq)
  unfold simultaneousFailure
  apply sum_le_sum
  intro x _
  have nn : 0 ≤ ∏ j, law j (x j) := prod_nonneg fun j _ => (hlaw j).1 _
  apply comp _ _ _ nn
  intro b
  let R := observed outside x (ε + 2*η)
  have sub : R ⊆ population outside truth := by
    intro z hz
    unfold R observed at hz
    unfold population
    obtain ⟨ho,ht⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨ho, ?_⟩
    exact lt_of_le_of_ne (excessNonneg _ _) (fun h0 => b ⟨z.1,z.2,Or.inl ⟨ht,h0.symm⟩⟩)
  have wit : witness ⊆ R := by
    intro z hz
    unfold R observed
    exact mem_filter.mpr ⟨hw hz,by
      by_contra hn
      exact b ⟨z.1,z.2,Or.inr ⟨hstrong z hz,hn⟩⟩⟩
  exact ⟨packing_lower_bound edges compatible gain R witness wit hdis,
    lower_bound_and_saturation edges compatible gain R _ he sub F hF hc hcov⟩

end CamusQuartetStop
