import QuartetDesign.Calibration

set_option autoImplicit false

namespace QuartetDesign

theorem wrong_range {S : Type} (q : S → Fin 3 → ℝ) (hq : RuleValid q)
    (s : S) (i : Fin 3) : 0 ≤ wrong (q s) i ∧ wrong (q s) i ≤ 1 := by
  have h0 := (hq s).1 0
  have h1 := (hq s).1 1
  have h2 := (hq s).1 2
  have hs := (hq s).2
  have hi : q s i ≤ decisionMass (q s) := by
    unfold decisionMass
    fin_cases i
    · change q s 0 ≤ _
      linarith
    · change q s 1 ≤ _
      linarith
    · change q s 2 ≤ _
      linarith
  exact ⟨sub_nonneg.mpr hi, (sub_le_self _ ((hq s).1 i)).trans hs⟩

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
    conv_rhs => rw [← hsum]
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


theorem square_cell (m : ℕ) (hm : 0 < m) (x : ℝ)
    (hx : 0 ≤ x) (hb : x ≤ (m : ℝ)^2 + m) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ m ∧ (j : ℝ)^2 - j ≤ x ∧ x ≤ (j : ℝ)^2 + j := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : x ≤ (m : ℝ)^2 + m
    · by_cases hm0 : m = 0
      · subst m
        exact ⟨1, le_rfl, le_rfl, by norm_num; exact hx, hb⟩
      obtain ⟨j,hj,hu,hl,hr⟩ := ih (by omega) h
      exact ⟨j,hj,by omega,hl,hr⟩
    exact ⟨m+1,by omega,le_rfl,by push_cast; linarith,hb⟩

/-- Rounding the midpoint of the physical and payoff-weighted frequencies bounds the mean inverse likelihood ratio. -/
theorem posterior_grid (m : ℕ) (hm : 0 < m) (p r : ℝ)
    (hp : 0 < p) (hp' : p ≤ 1/2) (hr : 0 ≤ r) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ m ∧
      ∃ q : ℝ, q = (j : ℝ)^2 / (2*(m : ℝ)^2) ∧ 0 < q ∧ q ≤ 1/2 ∧
        r*(p/q) + (1-r)*((1-p)/(1-q)) ≤ 1 + 1/(m : ℝ)^2 := by
  have hm' : 0 < (m : ℝ) := by positivity
  let z := (p+r)/2
  by_cases h : z ≤ 1/2
  · obtain ⟨j,hj,hu,hl,hb⟩ := square_cell m hm (2*(m : ℝ)^2*z)
      (by positivity) (by nlinarith [mul_nonneg (sq_nonneg (m : ℝ)) (sub_nonneg.mpr h)])
    have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
    have hu' : (j : ℝ) ≤ m := by exact_mod_cast hu
    let q := (j : ℝ)^2 / (2*(m : ℝ)^2)
    have hq : 0 < q := by unfold q; positivity
    have hq' : q ≤ 1/2 := by
      unfold q
      apply (div_le_iff₀ (by positivity : 0 < 2*(m : ℝ)^2)).2
      nlinarith
    refine ⟨j,hj,hu,q,rfl,hq,hq',?_⟩
    have hq1 : 0 < 1-q := by linarith
    have mult : 2*(m : ℝ)^2*q = (j : ℝ)^2 := by
      unfold q
      field_simp
    have hh : (z-q)^2 * (m : ℝ)^2 ≤ q*(1-q) := by
      have step : (2*(m : ℝ)^2*(z-q))^2 ≤ (j : ℝ)^2 :=
        sq_le_sq' (by linarith) (by linarith)
      apply le_of_mul_le_mul_left _ (show 0 < 4*(m : ℝ)^2 by positivity)
      nlinarith only [step,mult,mul_nonneg (show 0 ≤ (m : ℝ)^2*q by positivity)
        (show 0 ≤ 1-2*q by linarith)]
    have hrp : (r-q)*(p-q) ≤ (z-q)^2 := by
      unfold z
      nlinarith [sq_nonneg (p-r)]
    field_simp
    nlinarith only [hh,mul_le_mul_of_nonneg_right hrp (sq_nonneg (m : ℝ))]
  refine ⟨m,hm,le_rfl,1/2,by field_simp,by norm_num,le_rfl,?_⟩
  have hv : 0 ≤ 1/(m : ℝ)^2 := by positivity
  unfold z at h
  have hs : 0 ≤ (r-1/2)*(1/2-p) := mul_nonneg (by linarith) (by linarith)
  apply le_add_of_le_of_nonneg _ hv
  ring_nf at hs ⊢
  linarith

/-- An affine lower bound for a product of likelihood ratios. -/
theorem likelihood_tangent (k l : ℕ) (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    1 ≤ (x^k * y^l)⁻¹ + (k : ℝ)*(x-1) + (l : ℝ)*(y-1) := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (x^k * y^l)⁻¹ by positivity)
  rw [Real.log_inv, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h
  linarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hx) (Nat.cast_nonneg (α := ℝ) k),
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hy) (Nat.cast_nonneg (α := ℝ) l)]

theorem atom_bound (k l : ℕ) (p q c : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hq : 0 < q) (hq1 : q < 1) (hc : 0 < c) :
    p^k*(1-p)^l ≤ c^(k+l)*(q^k*(1-q)^l) +
      p^k*(1-p)^l*((k : ℝ)*(p/q/c-1)+(l : ℝ)*((1-p)/(1-q)/c-1)) := by
  have h1 : 0 < 1-p := by linarith
  have h2 : 0 < 1-q := by linarith
  have h := likelihood_tangent k l (p/q/c) ((1-p)/(1-q)/c) (by positivity) (by positivity)
  have eq : p^k*(1-p)^l*((p/q/c)^k*((1-p)/(1-q)/c)^l)⁻¹ =
      c^(k+l)*(q^k*(1-q)^l) := by
    rw [pow_add]
    simp only [div_pow]
    field_simp
  rw [← eq]
  nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ p^k*(1-p)^l by positivity)]

theorem weighted_grid (m : ℕ) (hm : 0 < m) (p a b : ℝ)
    (hp : 0 < p) (hp' : p ≤ 1/2) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ j : ℕ, j ≤ m ∧
      ∃ q : ℝ, q = (j : ℝ)^2 / (2*(m : ℝ)^2) ∧ 0 < q ∧ q ≤ 1/2 ∧
        a*(p/q/(1+1/(m : ℝ)^2)-1) + b*((1-p)/(1-q)/(1+1/(m : ℝ)^2)-1) ≤ 0 := by
  obtain ⟨j,_,hu,q,hq,h0,h1,h⟩ := posterior_grid m hm p (a/(a+b)) hp hp' (by positivity)
  refine ⟨j,hu,q,hq,h0,h1,?_⟩
  rcases (show 0 ≤ a+b by positivity).eq_or_lt with hsum|hsum
  · rw [show a = 0 by linarith,show b = 0 by linarith]
    simp
  have h' := mul_le_mul_of_nonneg_left h hsum.le
  have e : (a+b)*(a/(a+b)) = a := mul_div_cancel₀ _ hsum.ne'
  have d : a*(p/q)+b*((1-p)/(1-q)) ≤ (a+b)*(1+1/(m : ℝ)^2) := by
    linarith only [h',congrArg (fun t => t*(p/q)) e,congrArg (fun t => t*((1-p)/(1-q))) e]
  have hc : 0 < 1+1/(m : ℝ)^2 := by positivity
  rw [mul_sub, mul_sub b _ 1, mul_one, mul_one, ← mul_div_assoc a _ (1+1/(m : ℝ)^2), ← mul_div_assoc b _ (1+1/(m : ℝ)^2)]
  linarith only [(div_le_iff₀ hc).2 d, add_div (a*(p/q)) (b*((1-p)/(1-q))) (1+1/(m : ℝ)^2)]

/-- One grid point works for the whole nonnegative polynomial. -/
theorem bernstein_grid (n m : ℕ) (hm : 0 < m) (p : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 1/2) (w : Fin (n+1) → ℝ) (hw : ∀ k, 0 ≤ w k) :
    ∃ j : ℕ, j ≤ m ∧
      ∃ q : ℝ, q = (j : ℝ)^2 / (2*(m : ℝ)^2) ∧
      (∑ k, w k * (p^k.val*(1-p)^(n-k.val))) ≤
      (1+1/(m : ℝ)^2)^n * ∑ k, w k * (q^k.val*(1-q)^(n-k.val)) := by
  let c := 1+1/(m : ℝ)^2
  have hc : 0 < c := by unfold c; positivity
  have h1 : 1 ≤ c^n := one_le_pow₀ (show 1 ≤ c by unfold c; exact le_add_of_nonneg_right (by positivity))
  let f (k : Fin (n+1)) := w k * (p^k.val*(1-p)^(n-k.val))
  have hp1 : 0 < 1-p := by linarith
  have hf (k) : 0 ≤ f k := by unfold f; exact mul_nonneg (hw k) (by positivity)
  rcases hp.eq_or_lt with e | he
  · refine ⟨0,Nat.zero_le _,p,by simp [← e],?_⟩
    exact le_mul_of_one_le_left (Finset.sum_nonneg fun k _ => hf k) h1
  let a (k : Fin (n+1)) := f k * (k.val : ℝ)
  let b (k : Fin (n+1)) := f k * ((n-k.val : ℕ) : ℝ)
  obtain ⟨j,hu,q,hq,h0,h2,hh⟩ := weighted_grid m hm p (∑ k, a k) (∑ k, b k) he hp'
    (Finset.sum_nonneg fun k _ => mul_nonneg (hf k) (by positivity))
    (Finset.sum_nonneg fun k _ => mul_nonneg (hf k) (by positivity))
  refine ⟨j,hu,q,hq,?_⟩
  apply le_trans _ (add_le_of_nonpos_right hh)
  rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  have h := atom_bound k.val (n-k.val) p q c he (by linarith) h0 (by linarith) hc
  rw [Nat.add_sub_of_le (by omega : k.val ≤ n)] at h
  unfold a b f
  unfold c at h
  linarith only [mul_le_mul_of_nonneg_left h (hw k)]

theorem square_grid_transfer (n m : ℕ) (hm : 0 < m) (F : Params → ℝ)
    (hpoly : ∀ p, Valid p → ∀ i : Fin 5, ∃ w : Fin (n+1) → ℝ, (∀ k, 0 ≤ w k) ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ 1/2 → F (Function.update p i t) =
        ∑ k, w k * (t^k.val*(1-t)^(n-k.val)))
    (a : ℝ) (hg : ∀ p, Valid p → (∀ i, ∃ j : ℕ, j ≤ m ∧
        p i = (j : ℝ)^2 / (2*(m : ℝ)^2)) → F p ≤ a)
    (p : Params) (hp : Valid p) :
    F p ≤ (1+1/(m : ℝ)^2)^(5*n) * a := by
  let c := 1+1/(m : ℝ)^2
  have hc : 0 < c := by unfold c; positivity
  have step (l : ℕ) (hl : l ≤ 5) :
      ∃ r : Params, Valid r ∧ (∀ i : Fin 5, i.val < l →
        ∃ j : ℕ, j ≤ m ∧ r i = (j : ℝ)^2 / (2*(m : ℝ)^2)) ∧ F p ≤ c^(l*n) * F r := by
    induction l with
    | zero => exact ⟨p,hp,fun i hi => by omega,by simp⟩
    | succ l ih =>
      obtain ⟨r,hr,he,hf⟩ := ih (by omega)
      let i : Fin 5 := ⟨l,by omega⟩
      obtain ⟨w,hw,hwf⟩ := hpoly r hr i
      obtain ⟨j,hj,q,hq,hb⟩ := bernstein_grid n m hm (r i) (hr i).1 (hr i).2 w hw
      have hj' : (j : ℝ) ≤ m := by exact_mod_cast hj
      have h0 : 0 ≤ q := by rw [hq]; positivity
      have h1 : q ≤ 1/2 := by
        rw [hq]
        apply (div_le_iff₀ (by positivity : 0 < 2*(m : ℝ)^2)).2
        nlinarith
      refine ⟨Function.update r i q,?_,?_,hf.trans ?_⟩
      · intro u
        by_cases hu : u = i
        · simpa [hu] using (show 0 ≤ q ∧ q ≤ 1/2 from ⟨h0,h1⟩)
        simpa [hu] using hr u
      · intro u hu
        by_cases h : u = i
        · exact ⟨j,hj,by simp [h,hq]⟩
        rw [Function.update_of_ne h]
        exact he u (by have : i.val = l := rfl; omega)
      · rw [Nat.succ_mul,pow_add,mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [← hwf (r i) (hr i).1 (hr i).2,Function.update_eq_self,← hwf q h0 h1] at hb
        exact hb
  obtain ⟨r,hr,he,hf⟩ := step 5 le_rfl
  exact hf.trans (mul_le_mul_of_nonneg_left (hg r hr fun i => he i i.isLt) (by positivity))


theorem expected_nonneg (p : Params) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (f : Outcome → ℝ) (hf : ∀ a, 0 ≤ f a) : 0 ≤ expected p f := by
  rw [← raw_formula]
  have h {t x y : ℝ} (ht : 0 ≤ t ∧ t ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      0 ≤ mix t x y :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hx) (mul_nonneg ht.1 hy)
  unfold raw interp5 interp4 interp3 interp2 interp1
  apply h (hp 0) <;> apply h (hp 1) <;> apply h (hp 2) <;>
    apply h (hp 3) <;> apply h (hp 4) <;> apply hf

theorem expected_affine (p : Params) (i : Fin 5) (t : ℝ) (f : Outcome → ℝ) :
    expected (Function.update p i t) f =
    (1-t) * expected (Function.update p i 0) f + t * expected (Function.update p i 1) f := by
  simp only [← raw_formula,raw,interp5,interp4,interp3,interp2,interp1,mix]
  fin_cases i <;> norm_num [Function.update] <;> ring

theorem expected_sum (n : ℕ) (p : Params) (w : Outcome → Fin (n+1) → ℝ)
    (z : Fin (n+1) → ℝ) :
    expected p (fun a => ∑ k, w a k * z k) =
      ∑ k, expected p (fun a => w a k) * z k := by
  simp only [expected,Finset.mul_sum,add_mul,mul_assoc,Finset.sum_add_distrib]

theorem bernstein_step (n : ℕ) (a b : Fin (n+1) → ℝ)
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) :
    ∃ w : Fin (n+2) → ℝ, (∀ k, 0 ≤ w k) ∧ ∀ t : ℝ,
      (1-t) * (∑ k, a k * (t^k.val*(1-t)^(n-k.val))) +
        t * (∑ k, b k * (t^k.val*(1-t)^(n-k.val))) =
        ∑ k, w k * (t^k.val*(1-t)^(n+1-k.val)) := by
  let A (k : Fin (n+2)) := if h : k.val < n+1 then a ⟨k.val,h⟩ else 0
  let B (k : Fin (n+2)) := if h : 0 < k.val then b ⟨k.val-1,by omega⟩ else 0
  refine ⟨fun k => A k + B k,fun k => add_nonneg ?_ ?_,?_⟩
  · unfold A; split <;> simp [ha]
  · unfold B; split <;> simp [hb]
  intro t
  simp only [add_mul,Finset.sum_add_distrib]
  congr 1
  · conv_rhs => rw [Fin.sum_univ_castSucc]
    rw [Finset.mul_sum]
    simp only [A, Fin.val_last, lt_self_iff_false, ↓reduceDIte,zero_mul,add_zero]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Fin.val_castSucc,k.isLt,↓reduceDIte,Fin.eta]
    rw [show n+1-k.val = n-k.val+1 by omega, pow_succ]
    ring
  · conv_rhs => rw [Fin.sum_univ_succ]
    rw [Finset.mul_sum]
    simp only [B,Fin.val_zero,lt_self_iff_false,↓reduceDIte,zero_mul,zero_add]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Fin.val_succ,Nat.succ_pos,↓reduceDIte,Nat.add_sub_cancel,Fin.eta,
      Nat.add_sub_add_right, pow_succ]
    ring

/-- Condition on the chosen edge flip at the first site and collect equal powers. -/
theorem sample_bernstein (n : ℕ) (f : List Outcome → ℝ) (hf : ∀ xs, 0 ≤ f xs)
    (p : Params) (hp : Valid p) (i : Fin 5) :
    ∃ w : Fin (n+1) → ℝ, (∀ k, 0 ≤ w k) ∧ ∀ t : ℝ,
      sample n (Function.update p i t) f =
        ∑ k, w k * (t^k.val*(1-t)^(n-k.val)) := by
  induction n generalizing f with
  | zero => exact ⟨fun _ => f [],fun _ => hf [],fun t => by simp [sample]⟩
  | succ n ih =>
    choose w hw he using fun a => ih (fun xs => f (a::xs)) (fun xs => hf _)
    let v (u : ℝ) (k : Fin (n+1)) := expected (Function.update p i u) (fun a => w a k)
    have hv (u : ℝ) (hu : 0 ≤ u ∧ u ≤ 1) (k) : 0 ≤ v u k := by
      apply expected_nonneg _ _ _ (fun a => hw a k)
      intro j
      by_cases h : j = i
      · simpa [h] using hu
      rw [Function.update_of_ne h]
      exact ⟨(hp j).1,(hp j).2.trans (by norm_num)⟩
    obtain ⟨g,hg,eq⟩ := bernstein_step n (v 0) (v 1) (hv 0 (by norm_num)) (hv 1 (by norm_num))
    refine ⟨g,hg,fun t => ?_⟩
    rw [sample,expected_affine,← eq t]
    simp_rw [he]
    rw [expected_sum n _ w (fun k => t^k.val*(1-t)^(n-k.val)),
        expected_sum n _ w (fun k => t^k.val*(1-t)^(n-k.val))]

theorem square_risk {S : Type} (n m : ℕ) (hm : 0 < m)
    (encode : List Outcome → S) (q : S → Fin 3 → ℝ) (hq : RuleValid q)
    (a : ℝ) (hg : ∀ i p, Valid p → (∀ u, ∃ j : ℕ, j ≤ m ∧
        p u = (j : ℝ)^2 / (2*(m : ℝ)^2)) → topologyRisk n encode q i p ≤ a)
    (i : Fin 3) (p : Params) (hp : Valid p) :
    topologyRisk n encode q i p ≤ (1+1/(m : ℝ)^2)^(5*n)*a := by
  apply square_grid_transfer n m hm (topologyRisk n encode q i) _ a (hg i) p hp
  intro r hr u
  obtain ⟨w,hw,he⟩ := sample_bernstein n
    (fun xs => wrong (q (encode (xs.map (relabel i)))) i)
    (fun _ => (wrong_range q hq _ _).1) r hr u
  exact ⟨w,hw,fun t _ _ => he t⟩


theorem square_mesh (n m : ℕ) (hm : 0 < m) :
    1-((1+1/(m : ℝ)^2)^(5*n))⁻¹ ≤ 5*(n : ℝ)/(1+(m : ℝ)^2) := by
  have hm' : 0 < (m : ℝ) := by positivity
  have h : -2 ≤ -(1/(1+(m : ℝ)^2)) := by
    have h' : 1/(1+(m : ℝ)^2) ≤ 1 := (div_le_one (by positivity)).2 (by nlinarith)
    linarith
  have s := one_add_mul_le_pow h (5*n)
  rw [← inv_pow,show (1+1/(m : ℝ)^2)⁻¹ = 1 + -(1/(1+(m : ℝ)^2)) by field_simp; ring]
  push_cast at s
  rw [mul_neg, ← mul_div_assoc, mul_one] at s
  linarith

/-- A multiplicative risk certificate on a squared grid gives an absolute objective bound independent of the error level. -/
theorem square_design {S : Type} [Fintype S]
    (n m : ℕ) (hm : 0 < m) (encode : List Outcome → S)
    (w : S → ℝ) (hw : ∀ s, 0 ≤ w s) (hsum : ∑ s, w s = 1)
    (a : ℝ) (q : S → Fin 3 → ℝ) (hq : RuleValid q)
    (hg : ∀ i p, Valid p → (∀ u, ∃ j : ℕ, j ≤ m ∧
        p u = (j : ℝ)^2 / (2*(m : ℝ)^2)) → topologyRisk n encode q i p ≤ a)
    (hopt : ∀ r, RuleValid r →
      (∀ i p, Valid p → (∀ u, ∃ j : ℕ, j ≤ m ∧
        p u = (j : ℝ)^2 / (2*(m : ℝ)^2)) → topologyRisk n encode r i p ≤ a) →
      abstention w q ≤ abstention w r) :
    let t := ((1+1/(m : ℝ)^2)^(5*n))⁻¹
    RuleValid (scaled t q) ∧
    (∀ i p, Valid p → topologyRisk n encode (scaled t q) i p ≤ a) ∧
    abstention w (scaled t q) = 1-t+t*abstention w q ∧
    (∀ r, RuleValid r → (∀ i p, Valid p → topologyRisk n encode r i p ≤ a) →
      abstention w q ≤ abstention w r ∧
      abstention w (scaled t q) ≤ abstention w r+5*(n : ℝ)/(1+(m : ℝ)^2)) := by
  intro t
  have ht : 0 ≤ t ∧ t ≤ 1 := by
    unfold t
    exact ⟨by positivity,inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))⟩
  refine ⟨scaled_valid q hq _ ht,?_,abstention_scaled w hsum q t,?_⟩
  · intro i p hp
    rw [topologyRisk_scaled]
    apply (mul_le_mul_of_nonneg_left (square_risk n m hm encode q hq a hg i p hp) ht.1).trans
    unfold t
    rw [inv_mul_cancel_left₀ (by positivity)]
  intro r hr hrisk
  have ho := hopt r hr (fun i p hv _ => hrisk i p hv)
  refine ⟨ho,?_⟩
  rw [abstention_scaled w hsum q t]
  have mesh : 1-t ≤ 5*(n : ℝ)/(1+(m : ℝ)^2) := square_mesh n m hm
  linarith [mul_le_of_le_one_left (abstention_range w hw hsum q hq).1 ht.2]



theorem sample_offset (n : ℕ) (p : Params) (f g : List Outcome → ℝ) :
    sample n p (fun x => 1+f x-g x) = 1+sample n p f-sample n p g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [sample,ih,expected,prob0]
    ring

/-- Uniform transfer of the regret comparison for a fixed competitor and topology. -/
theorem regret_transfer (n m : ℕ) (hm : 0 < m) (f g : List Outcome → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (r : ℝ) (hgrid : ∀ p, Valid p → (∀ u, ∃ j : ℕ, j ≤ m ∧
      p u = (j : ℝ)^2 / (2*(m : ℝ)^2)) → sample n p f - sample n p g ≤ r)
    (p : Params) (hp : Valid p) :
    let t := ((1+1/(m : ℝ)^2)^(5*n))⁻¹
    sample n p f - sample n p (fun x => t*g x) ≤ r + 2*(1-t) := by
  intro t
  have lim : 1+sample n p f-sample n p g ≤ (1+1/(m : ℝ)^2)^(5*n)*(1+r) := by
    rw [← sample_offset]
    apply square_grid_transfer n m hm (fun q => sample n q (fun x => 1+f x-g x)) _ _ _ p hp
    · intro q hq i
      obtain ⟨w,hw,he⟩ := sample_bernstein n (fun x => 1+f x-g x)
        (fun x => by linarith [(hf x).1,(hg x).2]) q hq i
      exact ⟨w,hw,fun u _ _ => he u⟩

    · intro q hq h
      rw [sample_offset]
      linarith [hgrid q hq h]
  have ht : t ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
  have hl := mul_le_mul_of_nonneg_left lim (show 0 ≤ t by unfold t; positivity)
  have hc : t*((1+1/(m : ℝ)^2)^(5*n)*(1+r)) = 1+r := inv_mul_cancel_left₀ (by positivity) _
  rw [sample_scale]
  linarith only [hl,hc,mul_nonneg (sub_nonneg.mpr ht)
    (sub_nonneg.mpr (sample_range n p hp f hf).2)]

theorem regret_lower (z y r t : ℝ) (hz : z ≤ 1) (ht : t ≤ 1)
    (h : t*z-y ≤ r) : z-y ≤ r+(1-t) := by
  nlinarith

/-- At the half-informative law, the error constraints give three supporting lines. -/
theorem oracle_envelope (a b u d₀ d₁ d₂ z₀ z₁ z₂ : ℝ)
    (hb : 0 ≤ b) (hu : u ≤ 1) (hs : d₀+d₁+d₂ = 2*b)
    (ht : z₀+z₁+z₂ = 2*u) (hd : d₀ ≤ b) (h : d₀+z₀ ≤ 2*a)
    (h₀ : 3*d₀+z₀ ≤ 4*a) (h₁ : 3*d₁+z₁ ≤ 4*a) (h₂ : 3*d₂+z₂ ≤ 4*a) :
    (b+u)/2 ≤ min (5*a/2) (min ((5*a+1)/4) (a+1/3)) := by
  simp only [le_min_iff]
  constructor
  · linarith
  constructor <;> linarith

theorem regret_one_lower (a H R b u v w : ℝ) (h0 : 3*a/2-b ≤ R)
    (h1 : H-(b+u)/2 ≤ R) (h2 : H-(b+v)/2 ≤ R) (h3 : H-(b+w)/2 ≤ R)
    (h4 : 5*b+u+v+w ≤ 12*a) :
    3/4*(H-3*a/2) ≤ R := by
  linarith

/-- The symmetric rule has total masses b and u and wrong commitments
d on the uninformative or matching observation and z on other observations. -/
theorem regret_one_witness (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 2/3) :
    let H := min (5*a/2) (min ((5*a+1)/4) (a+1/3))
    let R := 3/4*(H-3*a/2)
    let b := 3*a/2-R
    let u := 3*a/2+5*R/3
    let d := a-2*R/3
    let z := a+2*R
    0 ≤ R ∧ 0 ≤ b ∧ b ≤ 1 ∧ 0 ≤ u ∧ u ≤ 1 ∧
    2*b/3 = d ∧ 0 ≤ u-d ∧ 0 ≤ u-z ∧ (u-d)+2*(u-z) = u ∧
    d ≤ a ∧ d ≤ z ∧ 3*d+z ≤ 4*a ∧ 5*d+d+2*z ≤ 8*a ∧
    3*a/2-b ≤ R ∧ 3*a/2-(3*b+u)/4 ≤ R ∧ 3*a/2-(5*b+3*u)/8 ≤ R ∧
    H-(b+u)/2 ≤ R := by
  dsimp only
  simp only [min_def]
  split_ifs <;> (repeat' apply And.intro) <;> linarith

end QuartetDesign
