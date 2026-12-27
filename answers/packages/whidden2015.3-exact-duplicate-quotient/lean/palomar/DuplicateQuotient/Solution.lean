module
public import DuplicateQuotient.Main
@[expose] public section

namespace DuplicateQuotientChallenge
open DuplicateQuotient MeasureTheory
open scoped BigOperators ENNReal

theorem sum_over_constant_fibres {G T : Type*} [Fintype G] [Fintype T]
    [DecidableEq T] (p : G → T) (a : ℕ)
    (ha : ∀ t, Fintype.card {g // p g = t} = a) (f : T → ℝ≥0∞) :
    ∑ g, f (p g) = (a : ℝ≥0∞) * ∑ t, f t := by
  exact DuplicateQuotient.sum_over_constant_fibres p a ha f

theorem constant_fibre_card {G T : Type*} [Fintype G] [Fintype T]
    [DecidableEq T] (p : G → T) (a : ℕ)
    (ha : ∀ t, Fintype.card {g // p g = t} = a) :
    Fintype.card G = Fintype.card T * a := by
  exact DuplicateQuotient.constant_fibre_card p a ha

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
  exact DuplicateQuotient.continuous_chart_lift μ ν p a ha transport htransport hmap f hf

theorem topology_orbit_stabilizer {G X : Type*} [Group G] [Fintype G]
    [MulAction G X] (x : X) [Fintype (MulAction.orbit G x)]
    [Fintype (MulAction.stabilizer G x)] :
    Fintype.card (MulAction.orbit G x) * Fintype.card (MulAction.stabilizer G x) =
      Fintype.card G := by
  exact DuplicateQuotient.topology_orbit_stabilizer x

theorem evidence_bounds {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (f : X → ℝ) (hf : Integrable f μ) (L U : ℝ)
    (hl : ∀ᵐ x ∂μ, L ≤ f x) (hu : ∀ᵐ x ∂μ, f x ≤ U) :
    L ≤ ∫ x, f x ∂μ ∧ (∫ x, f x ∂μ) ≤ U := by
  exact DuplicateQuotient.evidence_bounds μ f hf L U hl hu

theorem edge_mass_symmetry {X C : Type*} [Fintype X] [DecidableEq C]
    (colour : X → C) (edge : X → X → ℝ)
    (hs : ∀ x y, edge x y = edge y x) (c d : C) :
    edgeMass colour edge c d = edgeMass colour edge d c := by
  exact DuplicateQuotient.edge_mass_symmetry colour edge hs c d

theorem coloured_edge_reciprocity {X C : Type*} [Fintype X] [DecidableEq C]
    (colour : X → C) (edge : X → X → ℝ) (k : C → C → ℝ)
    (hs : ∀ x y, edge x y = edge y x)
    (hk : ∀ x d, (∑ y : {y // colour y = d}, edge x y) = k (colour x) d)
    (c d : C) :
    (Fintype.card {x // colour x = c} : ℝ) * k c d =
      (Fintype.card {x // colour x = d} : ℝ) * k d c := by
  exact DuplicateQuotient.coloured_edge_reciprocity colour edge k hs hk c d

theorem mh_flow_balance (wx wy qxy qyx : ℝ) :
    min (wx * qxy) (wy * qyx) = min (wy * qyx) (wx * qxy) := by
  exact DuplicateQuotient.mh_flow_balance wx wy qxy qyx

theorem mh_acceptance_flow (a b : ℝ) (ha : 0 < a) :
    a * min 1 (b / a) = min a b := by
  exact DuplicateQuotient.mh_acceptance_flow a b ha

theorem raw_nni_ratio (mc md kcd kdc wc wd hc hd : ℝ)
    (hmc : mc ≠ 0) (hkcd : kcd ≠ 0) (hwc : wc ≠ 0) (hhd : hd ≠ 0)
    (balance : mc * kcd = md * kdc) :
    (md * wd * kdc * hc) / (mc * wc * kcd * hd) = (wd * hc) / (wc * hd) := by
  exact DuplicateQuotient.raw_nni_ratio mc md kcd kdc wc wd hc hd hmc hkcd hwc hhd balance

open scoped Classical

theorem profile_choice_card {K : Type*} [Fintype K] (n a : K → ℕ) :
    Fintype.card (ProfileChoices n a) = ∏ c, (n c).choose (a c) := by
  exact DuplicateQuotient.profile_choice_card n a

theorem hypergeometric_fibre_identity {K : Type*} [Fintype K] (n a : K → ℕ)
    (ha : ∀ c, a c ≤ n c) :
    (∏ c, (n c).choose (a c)) *
      (∏ c, (a c).factorial * (n c - a c).factorial) = ∏ c, (n c).factorial := by
  exact DuplicateQuotient.hypergeometric_fibre_identity n a ha

theorem named_clade_support {K : Type*} [Fintype K] (n a : K → ℕ)
    (clades : Finset (ProfileChoices n a)) :
    mean (fun s : ProfileChoices n a => if s ∈ clades then 1 else 0) =
      (clades.card : ℝ) / (∏ c, (n c).choose (a c) : ℕ) := by
  exact DuplicateQuotient.named_clade_support n a clades

theorem product_minus_bound {E : Type*} [DecidableEq E] (s : Finset E) (r : E → ℝ)
    (hr : ∀ e ∈ s, 0 ≤ r e ∧ r e ≤ 1) :
    1 - ∑ e ∈ s, r e ≤ ∏ e ∈ s, (1 - r e) := by
  exact DuplicateQuotient.product_minus_bound s r hr

theorem product_plus_aux {E : Type*} [DecidableEq E] (s : Finset E) (r : E → ℝ)
    (hr : ∀ e ∈ s, 0 ≤ r e) :
    (∏ e ∈ s, (1 + r e)) * (1 - ∑ e ∈ s, r e) ≤ 1 := by
  exact DuplicateQuotient.product_plus_aux s r hr

theorem product_budget_bounds {E : Type*} [Fintype E] (r : E → ℝ)
    (hr : ∀ e, 0 ≤ r e) (hb : (∑ e, r e) ≤ 1 / 8)
    (signs : E → Bool) :
    (7 : ℝ) / 8 ≤ ∏ e, signedFactor (r e) (signs e) ∧
      (∏ e, signedFactor (r e) (signs e)) ≤ (8 : ℝ) / 7 := by
  exact DuplicateQuotient.product_budget_bounds r hr hb signs

theorem mean_bounds {I : Type*} [Fintype I] [Nonempty I] (f : I → ℝ) (L U : ℝ)
    (hf : ∀ i, L ≤ f i ∧ f i ≤ U) : L ≤ mean f ∧ mean f ≤ U := by
  exact DuplicateQuotient.mean_bounds f L U hf

theorem site_factor_bounds {I E : Type*} [Fintype I] [Nonempty I] [Fintype E]
    (r : E → ℝ) (hr : ∀ e, 0 ≤ r e) (hb : (∑ e, r e) ≤ 1 / 8)
    (s : I → E → Bool) : (7 : ℝ) / 8 ≤ siteFactor r s ∧ siteFactor r s ≤ (8 : ℝ) / 7 := by
  exact DuplicateQuotient.site_factor_bounds r hr hb s

theorem two_site_factor_bounds {I E : Type*} [Fintype I] [Nonempty I] [Fintype E]
    (r : E → ℝ) (hr : ∀ e, 0 ≤ r e) (hb : (∑ e, r e) ≤ 1 / 8)
    (s t : I → E → Bool) :
    (49 : ℝ) / 64 ≤ twoSiteFactor r s t ∧ twoSiteFactor r s t ≤ (64 : ℝ) / 49 := by
  exact DuplicateQuotient.two_site_factor_bounds r hr hb s t

theorem uniform_fidelity_budget {E : Type*} [Fintype E] [Nonempty E]
    (r : E → ℝ) (h : ∀ e, r e ≤ 1 / (8 * Fintype.card E)) :
    (∑ e, r e) ≤ 1 / 8 := by
  exact DuplicateQuotient.uniform_fidelity_budget r h

theorem scaled_evidence_bounds {X I E : Type*} [MeasurableSpace X]
    [Fintype I] [Nonempty I] [Fintype E] (μ : Measure X) [IsProbabilityMeasure μ]
    (r : X → E → ℝ) (s t : I → E → Bool)
    (hr : ∀ᵐ x ∂μ, ∀ e, 0 ≤ r x e)
    (hb : ∀ᵐ x ∂μ, (∑ e, r x e) ≤ 1 / 8)
    (hi : Integrable (fun x => twoSiteFactor (r x) s t) μ) :
    2401 ≤ 3136 * (∫ x, twoSiteFactor (r x) s t ∂μ) ∧
      3136 * (∫ x, twoSiteFactor (r x) s t ∂μ) ≤ 4096 := by
  exact DuplicateQuotient.scaled_evidence_bounds μ r s t hr hb hi

theorem posterior_mass_bound (m : ℕ) (hm : 2 ≤ m) (N a b : ℝ) (hN : 0 < N)
    (hal : 2401 * N ≤ a) (hau : a ≤ 4096 * N)
    (hbl : 2401 * N * (2 * (m : ℝ) - 2) ≤ b) :
    a / (a + b) ≤ deletionBound m := by
  exact DuplicateQuotient.posterior_mass_bound m hm N a b hN hal hau hbl

theorem deletion_bound_strict (m : ℕ) (hm : 2 ≤ m) : deletionBound m < 1 / (m : ℝ) := by
  exact DuplicateQuotient.deletion_bound_strict m hm

theorem insertion_posterior_bound {R : Type*} [Fintype R] [Nonempty R]
    (m : ℕ) (hm : 2 ≤ m) (good : R → ℝ) (bad : R → Fin (2 * m - 2) → ℝ)
    (hg : ∀ r, 2401 ≤ good r ∧ good r ≤ 4096)
    (hb : ∀ r j, 2401 ≤ bad r j) :
    (∑ r, good r) / ((∑ r, good r) + ∑ r, ∑ j, bad r j) ≤ deletionBound m := by
  exact DuplicateQuotient.insertion_posterior_bound m hm good bad hg hb

theorem deletion_tv_event_bound (m : ℕ) (hm : 2 ≤ m) (posteriorEvent : ℝ)
    (hp : posteriorEvent ≤ deletionBound m) :
    1 - 1 / (m : ℝ) < 1 - posteriorEvent := by
  exact DuplicateQuotient.deletion_tv_event_bound m hm posteriorEvent hp

theorem pair_factor_bounds (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (s t : Bool) :
    1 - (2 * u + v) ≤ pairFactor u v s t ∧
      pairFactor u v s t ≤ 1 + (2 * u + v) := by
  exact DuplicateQuotient.pair_factor_bounds u v hu hv s t

theorem product_near_one {E : Type*} [Fintype E] (r z : E → ℝ)
    (hr : ∀ e, 0 ≤ r e) (hb : (∑ e, r e) ≤ 1 / 8)
    (hz : ∀ e, 1 - r e ≤ z e ∧ z e ≤ 1 + r e) :
    (7 : ℝ) / 8 ≤ ∏ e, z e ∧ (∏ e, z e) ≤ (8 : ℝ) / 7 := by
  exact DuplicateQuotient.product_near_one r z hr hb hz

theorem integrated_pair_bounds {I E : Type*} [Fintype I] [Nonempty I] [Fintype E]
    (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hb : (Fintype.card E : ℝ) * (2 * u + v) ≤ 1 / 8)
    (s t : I → E → Bool) :
    (7 : ℝ) / 8 ≤ integratedPairFactor u v s t ∧
      integratedPairFactor u v s t ≤ (8 : ℝ) / 7 := by
  exact DuplicateQuotient.integrated_pair_bounds u v hu hv hb s t

theorem exponential_moment_budget (d : ℕ) (hd : 0 < d) :
    (d : ℝ) * (2 / (24 * (d : ℝ) + 1) + 1 / (48 * (d : ℝ) + 1)) ≤ 1 / 8 := by
  exact DuplicateQuotient.exponential_moment_budget d hd

theorem ordinary_exponential_likelihood_bound {I E : Type*}
    [Fintype I] [Nonempty I] [Fintype E] [Nonempty E]
    (s t : I → E → Bool) :
    49 ≤ 56 * integratedPairFactor (1 / (24 * Fintype.card E + 1))
      (1 / (48 * Fintype.card E + 1)) s t ∧
      56 * integratedPairFactor (1 / (24 * Fintype.card E + 1))
        (1 / (48 * Fintype.card E + 1)) s t ≤ 64 := by
  exact DuplicateQuotient.ordinary_exponential_likelihood_bound s t

theorem exponential_posterior_mass_bound (m : ℕ) (hm : 2 ≤ m) (N a b : ℝ) (hN : 0 < N)
    (hal : 49 * N ≤ a) (hau : a ≤ 64 * N)
    (hbl : 49 * N * (2 * (m : ℝ) - 2) ≤ b) :
    a / (a + b) ≤ exponentialDeletionBound m := by
  exact DuplicateQuotient.exponential_posterior_mass_bound m hm N a b hN hal hau hbl

theorem exponential_deletion_bound_strict (m : ℕ) (hm : 2 ≤ m) :
    exponentialDeletionBound m < 1 / (m : ℝ) := by
  exact DuplicateQuotient.exponential_deletion_bound_strict m hm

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
  exact DuplicateQuotient.continuous_deletion_obstruction m hm μ fidelity s t hnonneg hbudget hint

end DuplicateQuotientChallenge
