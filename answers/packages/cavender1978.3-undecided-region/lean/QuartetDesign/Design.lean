import QuartetDesign.Calibration

set_option autoImplicit false

namespace QuartetDesign

theorem wrong_range {S : Type} (q : S → Fin 3 → ℝ) (hq : RuleValid q)
    (s : S) (i : Fin 3) : 0 ≤ wrong (q s) i ∧ wrong (q s) i ≤ 1 := by
  have h0 := (hq s).1 0
  have h1 := (hq s).1 1
  have h2 := (hq s).1 2
  have hs := (hq s).2
  fin_cases i <;> unfold wrong decisionMass at * <;> constructor <;> linarith

theorem scaled_valid {S : Type} (q : S → Fin 3 → ℝ) (hq : RuleValid q)
    (t : ℝ) (ht : 0 ≤ t ∧ t ≤ 1) : RuleValid (scaled t q) := by
  intro s
  refine ⟨fun i => mul_nonneg ht.1 ((hq s).1 i),?_⟩
  have hm : decisionMass (scaled t q s) = t*decisionMass (q s) := by
    unfold decisionMass scaled; ring
  rw [hm]
  have hs := (hq s).2
  nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr hs)]

theorem wrong_scaled {S : Type} (q : S → Fin 3 → ℝ) (t : ℝ) (s : S) (i : Fin 3) :
    wrong (scaled t q s) i = t*wrong (q s) i := by
  unfold wrong scaled decisionMass
  ring

theorem topologyRisk_scaled {S : Type} (n : ℕ) (encode : List Outcome → S)
    (q : S → Fin 3 → ℝ) (t : ℝ) (i : Fin 3) (p : Params) :
    topologyRisk n encode (scaled t q) i p = t*topologyRisk n encode q i p := by
  unfold topologyRisk risk
  simp only [wrong_scaled, sample_scale]

theorem abstention_range {S : Type} [Fintype S] (w : S → ℝ)
    (hw : ∀ s, 0 ≤ w s) (hsum : ∑ s, w s = 1)
    (q : S → Fin 3 → ℝ) (hq : RuleValid q) :
    0 ≤ abstention w q ∧ abstention w q ≤ 1 := by
  constructor
  · apply Finset.sum_nonneg
    intro s _
    exact mul_nonneg (hw s) (sub_nonneg.mpr ((hq s).2))
  · unfold abstention
    rw [← hsum]
    apply Finset.sum_le_sum
    intro s _
    have hm : 0 ≤ decisionMass (q s) := by
      unfold decisionMass
      exact add_nonneg (add_nonneg ((hq s).1 0) ((hq s).1 1)) ((hq s).1 2)
    nlinarith [mul_nonneg (hw s) hm]

theorem abstention_scaled {S : Type} [Fintype S] (w : S → ℝ)
    (hsum : ∑ s, w s = 1) (q : S → Fin 3 → ℝ) (t : ℝ) :
    abstention w (scaled t q) = 1-t+t*abstention w q := by
  unfold abstention
  have heq (s : S) : w s*(1-decisionMass (scaled t q s)) =
      (1-t)*w s+t*(w s*(1-decisionMass (q s))) := by
    unfold scaled decisionMass; ring
  simp_rw [heq]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum]
  ring

theorem topology_grid_extension {S : Type} (n m : ℕ) (hm : 0 < m)
    (encode : List Outcome → S) (q : S → Fin 3 → ℝ) (hq : RuleValid q)
    (a : ℝ) (hg : ∀ i p, Grid m p → Valid p → topologyRisk n encode q i p ≤ a)
    (i : Fin 3) (p : Params) (hp : Valid p) :
    topologyRisk n encode q i p ≤ a+delta n m := by
  unfold topologyRisk risk
  apply grid_risk_extension n m hm
  · intro xs; exact wrong_range q hq _ i
  · intro r hr hv; exact hg i r hr hv
  · exact hp

theorem repaired_coverage {S : Type} (n m : ℕ) (hm : 0 < m)
    (encode : List Outcome → S) (q : S → Fin 3 → ℝ) (hq : RuleValid q)
    (a : ℝ) (ha : 0 < a)
    (hg : ∀ i p, Grid m p → Valid p → topologyRisk n encode q i p ≤ a) :
    RuleValid (scaled (a/(a+delta n m)) q) ∧
      ∀ i p, Valid p → topologyRisk n encode (scaled (a/(a+delta n m)) q) i p ≤ a := by
  have hd : 0 ≤ delta n m := by unfold delta; positivity
  have had : 0 < a+delta n m := by linarith
  have ht : 0 ≤ a/(a+delta n m) ∧ a/(a+delta n m) ≤ 1 :=
    ⟨div_nonneg ha.le had.le, (div_le_one had).2 (by linarith)⟩
  refine ⟨scaled_valid q hq _ ht,?_⟩
  intro i p hp
  rw [topologyRisk_scaled]
  calc
    _ ≤ (a/(a+delta n m))*(a+delta n m) :=
      mul_le_mul_of_nonneg_left (topology_grid_extension n m hm encode q hq a hg i p hp) ht.1
    _ = a := div_mul_cancel₀ a (ne_of_gt had)

theorem grid_design_sandwich {S : Type} [Fintype S]
    (n m : ℕ) (hm : 0 < m) (encode : List Outcome → S)
    (w : S → ℝ) (hw : ∀ s, 0 ≤ w s) (hsum : ∑ s, w s = 1)
    (a : ℝ) (ha : 0 < a) (q : S → Fin 3 → ℝ) (hq : RuleValid q)
    (hg : ∀ i p, Grid m p → Valid p → topologyRisk n encode q i p ≤ a)
    (hopt : ∀ r, RuleValid r →
      (∀ i p, Grid m p → Valid p → topologyRisk n encode r i p ≤ a) →
      abstention w q ≤ abstention w r) :
    RuleValid (scaled (a/(a+delta n m)) q) ∧
    (∀ i p, Valid p → topologyRisk n encode (scaled (a/(a+delta n m)) q) i p ≤ a) ∧
    abstention w (scaled (a/(a+delta n m)) q) =
      (delta n m+a*abstention w q)/(a+delta n m) ∧
    (∀ r, RuleValid r → (∀ i p, Valid p → topologyRisk n encode r i p ≤ a) →
      abstention w q ≤ abstention w r ∧
      abstention w (scaled (a/(a+delta n m)) q) ≤
        abstention w r+delta n m/(a+delta n m)) := by
  have hd : 0 ≤ delta n m := by unfold delta; positivity
  have had : 0 < a+delta n m := by linarith
  rcases repaired_coverage n m hm encode q hq a ha hg with ⟨hv,hcov⟩
  have hid := abstention_scaled w hsum q (a/(a+delta n m))
  have halg : abstention w (scaled (a/(a+delta n m)) q) =
      (delta n m+a*abstention w q)/(a+delta n m) := by
    rw [hid]
    field_simp [ne_of_gt had]
    ring
  refine ⟨hv,hcov,halg,?_⟩
  intro r hr htrue
  have ho := hopt r hr (fun i p _ hp => htrue i p hp)
  refine ⟨ho,?_⟩
  have hq0 := (abstention_range w hw hsum q hq).1
  rw [halg]
  apply (div_le_iff₀ had).2
  have hcancel : (delta n m/(a+delta n m))*(a+delta n m) = delta n m :=
    div_mul_cancel₀ _ (ne_of_gt had)
  nlinarith [mul_nonneg hd hq0, mul_nonneg had.le (sub_nonneg.mpr ho)]

theorem grid_error_le_epsilon (n m : ℕ) (a eps : ℝ)
    (ha : 0 < a) (heps : 0 < eps) (hm : 0 < m)
    (hmesh : 3*(n : ℝ) ≤ 4*(m : ℝ)*a*eps) :
    delta n m/(a+delta n m) ≤ eps := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hd : 0 ≤ delta n m := by unfold delta; positivity
  have hdelta : delta n m ≤ a*eps := by
    unfold delta
    apply (div_le_iff₀ (by positivity : 0 < 4*(m : ℝ))).2
    nlinarith
  apply (div_le_iff₀ (by linarith : 0 < a+delta n m)).2
  nlinarith [mul_nonneg heps.le hd]

theorem common_law_lower_bound (q : Fin 3 → ℝ) (a : ℝ)
    (h : ∀ i, wrong q i ≤ a) : 1-3*a/2 ≤ 1-decisionMass q := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  unfold wrong decisionMass at *
  linarith

theorem sample_zero (n : ℕ) (f : List Outcome → ℝ) :
    sample n (fun _ => 0) f = f (List.replicate n (0 : Outcome)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
      simp [sample,expected,prob0,prob1,prob2,prob3,fidelity,ih,List.replicate_succ]

theorem minimax_lower_bound {S : Type} (n : ℕ) (encode : List Outcome → S)
    (q : S → Fin 3 → ℝ) (a : ℝ)
    (h : ∀ i p, Valid p → topologyRisk n encode q i p ≤ a) :
    1-3*a/2 ≤ 1-decisionMass (q (encode (List.replicate n (0 : Outcome)))) := by
  apply common_law_lower_bound
  intro i
  have hh := h i (fun _ => 0) (by intro j; norm_num)
  unfold topologyRisk risk at hh
  rw [sample_zero] at hh
  have hz : relabel i 0 = 0 := by fin_cases i <;> norm_num [relabel]
  simpa [List.map_replicate,hz] using hh

theorem minimax_attainment {S : Type} (n : ℕ) (encode : List Outcome → S)
    (a : ℝ) (ha : 0 ≤ a ∧ a ≤ 2/3) :
    RuleValid (constantRule (S := S) a) ∧
    (∀ i p, topologyRisk n encode (constantRule a) i p = a) ∧
    (∀ s : S, 1-decisionMass (constantRule a s) = 1-3*a/2) := by
  refine ⟨?_,?_,?_⟩
  · intro s
    constructor
    · intro i; unfold constantRule; exact div_nonneg ha.1 (by norm_num)
    · unfold decisionMass constantRule; linarith
  · intro i p
    unfold topologyRisk risk
    have heq : (fun xs => wrong (constantRule a (encode (List.map (relabel i) xs))) i) =
        (fun _ => a) := by
      funext xs
      unfold wrong constantRule decisionMass
      ring
    rw [heq,sample_const]
  · intro s; unfold decisionMass constantRule; ring

end QuartetDesign
