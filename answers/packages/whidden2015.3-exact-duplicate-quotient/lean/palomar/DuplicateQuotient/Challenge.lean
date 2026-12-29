module
public import Mathlib
@[expose] public section
open scoped BigOperators ENNReal
open MeasureTheory
namespace DuplicateQuotient

noncomputable def mean {I : Type*} [Fintype I] (f : I → ℝ) : ℝ :=
  (∑ i, f i) / Fintype.card I

def signedFactor (r : ℝ) (s : Bool) : ℝ := if s then 1 + r else 1 - r

noncomputable def siteFactor {I E : Type*} [Fintype I] [Fintype E]
    (r : E → ℝ) (signs : I → E → Bool) : ℝ :=
  mean (fun i => ∏ e, signedFactor (r e) (signs i e))

noncomputable def twoSiteFactor {I E : Type*} [Fintype I] [Fintype E]
    (r : E → ℝ) (s t : I → E → Bool) : ℝ := siteFactor r s * siteFactor r t

noncomputable def deletionBound (m : ℕ) : ℝ := 4096 / (4096 + 2401 * (2 * (m : ℝ) - 2))

noncomputable def exponentialDeletionBound (m : ℕ) : ℝ := 64 / (64 + 49 * (2 * (m : ℝ) - 2))

def pairFactor (u v : ℝ) (s t : Bool) : ℝ :=
  if s then (if t then 1 + 2 * u + v else 1 - v)
  else (if t then 1 - v else 1 - 2 * u + v)

noncomputable def integratedPairFactor {I E : Type*} [Fintype I] [Fintype E]
    (u v : ℝ) (s t : I → E → Bool) : ℝ :=
  mean (fun i => ∏ e, pairFactor u v (s i e) (t i e))

abbrev ProfileChoices {K : Type*} (n a : K → ℕ) :=
  (c : K) → {s : Finset (Fin (n c)) // s.card = a c}

noncomputable def edgeMass {X C : Type*} [Fintype X] [DecidableEq C]
    (colour : X → C) (edge : X → X → ℝ) (c d : C) : ℝ :=
  ∑ x : {x // colour x = c}, ∑ y : {y // colour y = d}, edge x y

end DuplicateQuotient

namespace DuplicateQuotientChallenge
open DuplicateQuotient MeasureTheory
open scoped BigOperators ENNReal

theorem sum_over_constant_fibres {G T : Type*} [Fintype G] [Fintype T]
    [DecidableEq T] (p : G → T) (a : ℕ)
    (ha : ∀ t, Fintype.card {g // p g = t} = a) (f : T → ℝ≥0∞) :
    ∑ g, f (p g) = (a : ℝ≥0∞) * ∑ t, f t := by
  sorry

theorem constant_fibre_card {G T : Type*} [Fintype G] [Fintype T]
    [DecidableEq T] (p : G → T) (a : ℕ)
    (ha : ∀ t, Fintype.card {g // p g = t} = a) :
    Fintype.card G = Fintype.card T * a := by
  sorry

theorem continuous_chart_lift {G T X Y : Type*}
    [Fintype G] [Nonempty G] [Fintype T] [DecidableEq T]
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : T → Measure Y) (p : G → T) (a : ℕ)
    (ha : ∀ t, Fintype.card {g // p g = t} = a)
    (transport : G → X → Y) (htransport : ∀ g, Measurable (transport g))
    (hmap : ∀ g, μ.map (transport g) = ν (p g))
    (f : Y → ℝ≥0∞) (hf : Measurable f) :
    (Fintype.card T : ℝ≥0∞) *
      (∫⁻ x, (Fintype.card G : ℝ≥0∞)⁻¹ * ∑ g, f (transport g x) ∂μ) =
        ∑ t, ∫⁻ y, f y ∂ν t := by
  sorry

theorem topology_orbit_stabilizer {G X : Type*} [Group G] [Fintype G]
    [MulAction G X] (x : X) [Fintype (MulAction.orbit G x)]
    [Fintype (MulAction.stabilizer G x)] :
    Fintype.card (MulAction.orbit G x) * Fintype.card (MulAction.stabilizer G x) =
      Fintype.card G := by
  sorry

theorem evidence_bounds {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (f : X → ℝ) (hf : Integrable f μ) (L U : ℝ)
    (hl : ∀ᵐ x ∂μ, L ≤ f x) (hu : ∀ᵐ x ∂μ, f x ≤ U) :
    L ≤ ∫ x, f x ∂μ ∧ (∫ x, f x ∂μ) ≤ U := by
  sorry

theorem edge_mass_symmetry {X C : Type*} [Fintype X] [DecidableEq C]
    (colour : X → C) (edge : X → X → ℝ)
    (hs : ∀ x y, edge x y = edge y x) (c d : C) :
    edgeMass colour edge c d = edgeMass colour edge d c := by
  sorry

theorem coloured_edge_reciprocity {X C : Type*} [Fintype X] [DecidableEq C]
    (colour : X → C) (edge : X → X → ℝ) (k : C → C → ℝ)
    (hs : ∀ x y, edge x y = edge y x)
    (hk : ∀ x d, (∑ y : {y // colour y = d}, edge x y) = k (colour x) d)
    (c d : C) :
    (Fintype.card {x // colour x = c} : ℝ) * k c d =
      (Fintype.card {x // colour x = d} : ℝ) * k d c := by
  sorry

theorem mh_flow_balance (wx wy qxy qyx : ℝ) :
    min (wx * qxy) (wy * qyx) = min (wy * qyx) (wx * qxy) := by
  sorry

theorem mh_acceptance_flow (a b : ℝ) (ha : 0 < a) :
    a * min 1 (b / a) = min a b := by
  sorry

theorem raw_nni_ratio (mc md kcd kdc wc wd hc hd : ℝ)
    (hmc : mc ≠ 0) (hkcd : kcd ≠ 0) (hwc : wc ≠ 0) (hhd : hd ≠ 0)
    (balance : mc * kcd = md * kdc) :
    (md * wd * kdc * hc) / (mc * wc * kcd * hd) = (wd * hc) / (wc * hd) := by
  sorry

open scoped Classical

theorem profile_choice_card {K : Type*} [Fintype K] (n a : K → ℕ) :
    Fintype.card (ProfileChoices n a) = ∏ c, (n c).choose (a c) := by
  sorry

theorem hypergeometric_fibre_identity {K : Type*} [Fintype K] (n a : K → ℕ)
    (ha : ∀ c, a c ≤ n c) :
    (∏ c, (n c).choose (a c)) *
      (∏ c, (a c).factorial * (n c - a c).factorial) = ∏ c, (n c).factorial := by
  sorry

theorem named_clade_support {K : Type*} [Fintype K] (n a : K → ℕ)
    (clades : Finset (ProfileChoices n a)) :
    mean (fun s : ProfileChoices n a => if s ∈ clades then 1 else 0) =
      (clades.card : ℝ) / (∏ c, (n c).choose (a c) : ℕ) := by
  sorry

theorem product_minus_bound {E : Type*} [DecidableEq E] (s : Finset E) (r : E → ℝ)
    (hr : ∀ e ∈ s, 0 ≤ r e ∧ r e ≤ 1) :
    1 - ∑ e ∈ s, r e ≤ ∏ e ∈ s, (1 - r e) := by
  sorry

theorem product_plus_aux {E : Type*} [DecidableEq E] (s : Finset E) (r : E → ℝ)
    (hr : ∀ e ∈ s, 0 ≤ r e) :
    (∏ e ∈ s, (1 + r e)) * (1 - ∑ e ∈ s, r e) ≤ 1 := by
  sorry

theorem product_budget_bounds {E : Type*} [Fintype E] (r : E → ℝ)
    (hr : ∀ e, 0 ≤ r e) (hb : (∑ e, r e) ≤ 1 / 8)
    (signs : E → Bool) :
    (7 : ℝ) / 8 ≤ ∏ e, signedFactor (r e) (signs e) ∧
      (∏ e, signedFactor (r e) (signs e)) ≤ (8 : ℝ) / 7 := by
  sorry

theorem mean_bounds {I : Type*} [Fintype I] [Nonempty I] (f : I → ℝ) (L U : ℝ)
    (hf : ∀ i, L ≤ f i ∧ f i ≤ U) : L ≤ mean f ∧ mean f ≤ U := by
  sorry

theorem site_factor_bounds {I E : Type*} [Fintype I] [Nonempty I] [Fintype E]
    (r : E → ℝ) (hr : ∀ e, 0 ≤ r e) (hb : (∑ e, r e) ≤ 1 / 8)
    (s : I → E → Bool) : (7 : ℝ) / 8 ≤ siteFactor r s ∧ siteFactor r s ≤ (8 : ℝ) / 7 := by
  sorry

theorem two_site_factor_bounds {I E : Type*} [Fintype I] [Nonempty I] [Fintype E]
    (r : E → ℝ) (hr : ∀ e, 0 ≤ r e) (hb : (∑ e, r e) ≤ 1 / 8)
    (s t : I → E → Bool) :
    (49 : ℝ) / 64 ≤ twoSiteFactor r s t ∧ twoSiteFactor r s t ≤ (64 : ℝ) / 49 := by
  sorry

theorem uniform_fidelity_budget {E : Type*} [Fintype E] [Nonempty E]
    (r : E → ℝ) (h : ∀ e, r e ≤ 1 / (8 * Fintype.card E)) :
    (∑ e, r e) ≤ 1 / 8 := by
  sorry

theorem scaled_evidence_bounds {X I E : Type*} [MeasurableSpace X]
    [Fintype I] [Nonempty I] [Fintype E] (μ : Measure X) [IsProbabilityMeasure μ]
    (r : X → E → ℝ) (s t : I → E → Bool)
    (hr : ∀ᵐ x ∂μ, ∀ e, 0 ≤ r x e)
    (hb : ∀ᵐ x ∂μ, (∑ e, r x e) ≤ 1 / 8)
    (hi : Integrable (fun x => twoSiteFactor (r x) s t) μ) :
    2401 ≤ 3136 * (∫ x, twoSiteFactor (r x) s t ∂μ) ∧
      3136 * (∫ x, twoSiteFactor (r x) s t ∂μ) ≤ 4096 := by
  sorry

theorem posterior_mass_bound (m : ℕ) (hm : 2 ≤ m) (N a b : ℝ) (hN : 0 < N)
    (hal : 2401 * N ≤ a) (hau : a ≤ 4096 * N)
    (hbl : 2401 * N * (2 * (m : ℝ) - 2) ≤ b) :
    a / (a + b) ≤ deletionBound m := by
  sorry

theorem deletion_bound_strict (m : ℕ) (hm : 2 ≤ m) : deletionBound m < 1 / (m : ℝ) := by
  sorry

theorem insertion_posterior_bound {R : Type*} [Fintype R] [Nonempty R]
    (m : ℕ) (hm : 2 ≤ m) (good : R → ℝ) (bad : R → Fin (2 * m - 2) → ℝ)
    (hg : ∀ r, 2401 ≤ good r ∧ good r ≤ 4096)
    (hb : ∀ r j, 2401 ≤ bad r j) :
    (∑ r, good r) / ((∑ r, good r) + ∑ r, ∑ j, bad r j) ≤ deletionBound m := by
  sorry

theorem deletion_tv_event_bound (m : ℕ) (hm : 2 ≤ m) (posteriorEvent : ℝ)
    (hp : posteriorEvent ≤ deletionBound m) :
    1 - 1 / (m : ℝ) < 1 - posteriorEvent := by
  sorry

theorem pair_factor_bounds (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (s t : Bool) :
    1 - (2 * u + v) ≤ pairFactor u v s t ∧
      pairFactor u v s t ≤ 1 + (2 * u + v) := by
  sorry

theorem product_near_one {E : Type*} [Fintype E] (r z : E → ℝ)
    (hr : ∀ e, 0 ≤ r e) (hb : (∑ e, r e) ≤ 1 / 8)
    (hz : ∀ e, 1 - r e ≤ z e ∧ z e ≤ 1 + r e) :
    (7 : ℝ) / 8 ≤ ∏ e, z e ∧ (∏ e, z e) ≤ (8 : ℝ) / 7 := by
  sorry

theorem integrated_pair_bounds {I E : Type*} [Fintype I] [Nonempty I] [Fintype E]
    (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hb : (Fintype.card E : ℝ) * (2 * u + v) ≤ 1 / 8)
    (s t : I → E → Bool) :
    (7 : ℝ) / 8 ≤ integratedPairFactor u v s t ∧
      integratedPairFactor u v s t ≤ (8 : ℝ) / 7 := by
  sorry

theorem exponential_moment_budget (d : ℕ) (hd : 0 < d) :
    (d : ℝ) * (2 / (24 * (d : ℝ) + 1) + 1 / (48 * (d : ℝ) + 1)) ≤ 1 / 8 := by
  sorry

theorem ordinary_exponential_likelihood_bound {I E : Type*}
    [Fintype I] [Nonempty I] [Fintype E] [Nonempty E]
    (s t : I → E → Bool) :
    49 ≤ 56 * integratedPairFactor (1 / (24 * Fintype.card E + 1))
      (1 / (48 * Fintype.card E + 1)) s t ∧
      56 * integratedPairFactor (1 / (24 * Fintype.card E + 1))
        (1 / (48 * Fintype.card E + 1)) s t ≤ 64 := by
  sorry

theorem exponential_posterior_mass_bound (m : ℕ) (hm : 2 ≤ m) (N a b : ℝ) (hN : 0 < N)
    (hal : 49 * N ≤ a) (hau : a ≤ 64 * N)
    (hbl : 49 * N * (2 * (m : ℝ) - 2) ≤ b) :
    a / (a + b) ≤ exponentialDeletionBound m := by
  sorry

theorem exponential_deletion_bound_strict (m : ℕ) (hm : 2 ≤ m) :
    exponentialDeletionBound m < 1 / (m : ℝ) := by
  sorry

theorem continuous_deletion_obstruction {R X I E : Type*}
    [Fintype R] [Nonempty R] [MeasurableSpace X]
    [Fintype I] [Nonempty I] [Fintype E]
    (m : ℕ) (hm : 2 ≤ m)
    (μ : R → Option (Fin (2 * m - 2)) → Measure X)
    [∀ r o, IsProbabilityMeasure (μ r o)]
    (fidelity : X → E → ℝ)
    (s t : R → Option (Fin (2 * m - 2)) → I → E → Bool)
    (hnonneg : ∀ r o, ∀ᵐ x ∂μ r o, ∀ e, 0 ≤ fidelity x e)
    (hbudget : ∀ r o, ∀ᵐ x ∂μ r o, (∑ e, fidelity x e) ≤ 1 / 8)
    (hint : ∀ r o, Integrable
      (fun x => twoSiteFactor (fidelity x) (s r o) (t r o)) (μ r o)) :
    let W := fun r o => 3136 *
      (∫ x, twoSiteFactor (fidelity x) (s r o) (t r o) ∂μ r o)
    (∑ r, W r none) /
      ((∑ r, W r none) + ∑ r, ∑ j, W r (some j)) < 1 / (m : ℝ) := by
  sorry

end DuplicateQuotientChallenge
