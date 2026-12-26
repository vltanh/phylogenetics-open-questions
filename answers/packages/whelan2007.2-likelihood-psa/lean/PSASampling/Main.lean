module

public import PSASampling.Defs

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open Finset PSASampling

namespace PSASamplingChallenge

private theorem normalized_pos {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (w : Ω → ℝ) (hw : ∀ x, 0 < w x) : 0 < normalizer w := by
  exact sum_pos (fun x _ => hw x) univ_nonempty

private theorem weighted_accept (u v f r : ℝ) (hu : 0 < u) (hf : 0 ≤ f) (hv : 0 ≤ v)
    (hr : 0 ≤ r) : u * (f * acceptChance u v f r) = min (u*f) (v*r) := by
  by_cases hz : f = 0
  · simp [hz, min_eq_left (mul_nonneg hv hr)]
  · have hp : 0 < u * f := mul_pos hu (lt_of_le_of_ne hf (Ne.symm hz))
    rw [← mul_assoc, acceptChance, mul_min_of_nonneg _ _ hp.le, mul_one,
      mul_div_cancel₀ _ hp.ne']

private theorem stationarity_of_balance {Ω : Type*} [Fintype Ω]
    (P : Ω → Ω → ℝ) (π : Ω → ℝ) (hP : stochastic P)
    (hb : ∀ x y, π x * P x y = π y * P y x) : stationarity P π := by
  intro y
  simp_rw [fun x => hb x y]
  rw [← mul_sum, hP.2 y, mul_one]

/-- Theorem 1, acceptance with the same ordered pluck and insertion choice. -/
theorem localBalance {Ω C : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype C]
    (w : Ω → ℝ) (a : Ω → C → ℝ) (q : C → Ω → Ω → ℝ)
    (hw : ∀ x, 0 < w x)
    (ha : ∀ x c, 0 ≤ a x c) (hasum : ∀ x, ∑ c, a x c = 1)
    (hq : ∀ c x y, 0 ≤ q c x y) (hqsum : ∀ c x, ∑ y, q c x y = 1) :
    stochastic (proposalKernel w a q) ∧ stationarity (proposalKernel w a q) (target w) ∧
      ∀ x y, target w x * proposalKernel w a q x y =
        target w y * proposalKernel w a q y x := by
  have hnonneg (x y : Ω) (c : C) : 0 ≤ choiceFlow a q x y c :=
    mul_nonneg (ha x c) (hq c x y)
  have haccept (x y : Ω) (c : C) :
      0 ≤ acceptChance (w x) (w y) (choiceFlow a q x y c) (choiceFlow a q y x c) ∧
        acceptChance (w x) (w y) (choiceFlow a q x y c) (choiceFlow a q y x c) ≤ 1 := by
    exact ⟨le_min zero_le_one (div_nonneg (mul_nonneg (hw y).le (hnonneg y x c))
      (mul_nonneg (hw x).le (hnonneg x y c))), min_le_left ..⟩
  have hmass (x y : Ω) : 0 ≤ acceptedMass w a q x y := by
    exact sum_nonneg (fun c _ => mul_nonneg (hnonneg x y c) (haccept x y c).1)
  have hbound (x : Ω) : ∑ y, acceptedMass w a q x y ≤ 1 := by
    calc
      _ ≤ ∑ y, ∑ c, choiceFlow a q x y c := by
        apply sum_le_sum
        intro y _
        apply sum_le_sum
        intro c _
        exact mul_le_of_le_one_right (hnonneg x y c) (haccept x y c).2
      _ = 1 := by
        rw [sum_comm]
        simp only [choiceFlow, ← mul_sum, hqsum, mul_one, hasum]
  have hP : stochastic (proposalKernel w a q) := by
    constructor
    · intro x y
      unfold proposalKernel
      split_ifs
      · exact add_nonneg (hmass x y) (sub_nonneg.mpr (hbound x))
      · exact add_nonneg (hmass x y) le_rfl
    · intro x
      simp [proposalKernel, sum_add_distrib]
  have hyx (x y : Ω) : w x * acceptedMass w a q x y = w y * acceptedMass w a q y x := by
    simp only [acceptedMass, mul_sum]
    apply sum_congr rfl
    intro c _
    rw [weighted_accept _ _ _ _ (hw x) (hnonneg x y c) (hw y).le (hnonneg y x c),
      weighted_accept _ _ _ _ (hw y) (hnonneg y x c) (hw x).le (hnonneg x y c), min_comm]
  have hb (x y : Ω) : target w x * proposalKernel w a q x y =
      target w y * proposalKernel w a q y x := by
    by_cases hxy : x = y
    · simp [hxy]
    · simp only [proposalKernel, hxy, Ne.symm hxy, ite_false, add_zero, target, div_mul_eq_mul_div]
      rw [hyx]
  exact ⟨hP, stationarity_of_balance _ _ hP hb, hb⟩

private theorem sum_target {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (w : Ω → ℝ) (hw : ∀ x, 0 < w x) : ∑ x, target w x = 1 := by
  simp only [target, ← sum_div]
  exact div_self (normalized_pos w hw).ne'

private theorem kernel_step_distribution {Ω : Type*} [Fintype Ω] (P : Ω → Ω → ℝ)
    (μ : Ω → ℝ) (hP : stochastic P) (hμ : ∀ x, 0 ≤ μ x) (hm : ∑ x, μ x = 1) :
    (∀ y, 0 ≤ ∑ x, μ x * P x y) ∧ (∑ y, ∑ x, μ x * P x y) = 1 := by
  constructor
  · intro y
    exact sum_nonneg (fun x _ => mul_nonneg (hμ x) (hP.1 x y))
  · rw [sum_comm]
    simp only [← mul_sum, hP.2, mul_one, hm]

private theorem minorized_contraction {Ω : Type*} [Fintype Ω]
    (P : Ω → Ω → ℝ) (π μ : Ω → ℝ) (c : ℝ) (hP : stochastic P)
    (hπ : ∑ x, π x = 1) (hstationary : stationarity P π) (hm : ∑ x, μ x = 1)
    (hminor : ∀ x y, c * π y ≤ P x y) :
    totalVariation (fun y => ∑ x, μ x * P x y) π ≤ (1-c) * totalVariation μ π := by
  let R (x y : Ω) := P x y - c * π y
  have hR (x y : Ω) : 0 ≤ R x y := sub_nonneg.mpr (hminor x y)
  have hr (x : Ω) : ∑ y, R x y = 1-c := by
    simp only [R, sum_sub_distrib, ← mul_sum, hP.2, hπ, mul_one]
  have hsum : ∑ x, (μ x - π x) = 0 := by simp [sum_sub_distrib, hm, hπ]
  have hd (y : Ω) : (∑ x, μ x * P x y) - π y =
      ∑ x, (μ x - π x) * R x y := by
    have hzero : ∑ x, (μ x - π x) * (c * π y) = 0 := by rw [← sum_mul, hsum, zero_mul]
    simp_rw [R, mul_sub, sum_sub_distrib, hzero, sub_zero, sub_mul, sum_sub_distrib]
    rw [hstationary y]
  unfold totalVariation
  dsimp only
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    _ = ∑ y, |∑ x, (μ x - π x) * R x y| := sum_congr rfl (fun y _ => congrArg abs (hd y))
    _ ≤ ∑ y, ∑ x, |μ x - π x| * R x y := by
      apply sum_le_sum
      intro y _
      simpa only [abs_mul, abs_of_nonneg (hR _ _)] using
        (abs_sum_le_sum_abs (fun x => (μ x - π x) * R x y) univ)
    _ = _ := by
      rw [sum_comm]
      simp only [← mul_sum, hr, mul_comm (1-c)]
      rw [sum_mul]

private theorem variation_le_one {Ω : Type*} [Fintype Ω] (μ ν : Ω → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ x, 0 ≤ ν x)
    (hm : ∑ x, μ x = 1) (hn : ∑ x, ν x = 1) :
    totalVariation μ ν ≤ 1 := by
  have hle : ∑ x, |μ x - ν x| ≤ ∑ x, (μ x + ν x) := by
    apply sum_le_sum
    intro x _
    simpa only [abs_of_nonneg (hμ x), abs_of_nonneg (hν x)] using abs_sub (μ x) (ν x)
  rw [sum_add_distrib, hm, hn] at hle
  unfold totalVariation
  linarith

private theorem geometric_minorization {Ω : Type*} [Fintype Ω] (P : Ω → Ω → ℝ)
    (π ν : Ω → ℝ) (c : ℝ) (hP : stochastic P)
    (hπ : ∀ x, 0 ≤ π x) (hp : ∑ x, π x = 1)
    (hstationary : stationarity P π)
    (hν : ∀ x, 0 ≤ ν x) (hn : ∑ x, ν x = 1)
    (hc : 0 < c) (hc1 : c ≤ 1)
    (hminor : ∀ x y, c * π y ≤ P x y) :
    (∀ t, totalVariation (iterate P ν t) π ≤ (1-c)^t) ∧
      ∀ μ : Ω → ℝ, (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
        stationarity P μ → μ = π := by
  constructor
  · have hm (t : ℕ) : (∀ x, 0 ≤ iterate P ν t x) ∧ (∑ x, iterate P ν t x) = 1 := by
      induction t with
      | zero => exact ⟨hν, hn⟩
      | succ t ih => exact kernel_step_distribution P (iterate P ν t) hP ih.1 ih.2
    intro t
    induction t with
    | zero => simpa [iterate] using variation_le_one ν π hν hπ hn hp
    | succ t ih =>
      rw [pow_succ, mul_comm]
      exact (minorized_contraction P π (iterate P ν t) c hP hp hstationary
        (hm t).2 hminor).trans (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hc1))
  · intro μ _ hm hμ
    have h := minorized_contraction P π μ c hP hp hstationary hm hminor
    have he : (fun y => ∑ x, μ x * P x y) = μ := funext hμ
    rw [he] at h
    have hz : totalVariation μ π ≤ 0 := by nlinarith
    have hsum : ∑ x, |μ x - π x| ≤ 0 := by
      unfold totalVariation at hz
      linarith
    funext x
    have hle : |μ x - π x| ≤ ∑ y, |μ y - π y| :=
      single_le_sum (fun y _ => abs_nonneg (μ y - π y)) (mem_univ x)
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (hle.trans hsum) (abs_nonneg _)))

/-- Theorem 2, global restart with uniform and guided insertion components. -/
theorem globalMixing {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (w guided ν : Ω → ℝ) (localKernel : Ω → Ω → ℝ)
    (γ δ cGuide maximum : ℝ)
    (hw : ∀ x, 0 < w x) (hmax : ∀ x, w x ≤ maximum)
    (hl : stochastic localKernel) (hstationary : stationarity localKernel (target w))
    (hguidesum : ∑ x, guided x = 1) (hcGuide : 0 ≤ cGuide)
    (hguide : ∀ x, cGuide * target w x ≤ guided x)
    (hγ : 0 < γ ∧ γ ≤ 1) (hδ : 0 < δ ∧ δ ≤ 1)
    (hν : ∀ x, 0 ≤ ν x) (hνsum : ∑ x, ν x = 1) :
    let uniform : Ω → ℝ := fun _ => 1 / (Fintype.card Ω : ℝ)
    let q := mix δ guided uniform
    let P := fun x y => (1-γ) * localKernel x y + γ * indMetropolis w q x y
    let c := γ * ((1-δ) * cGuide +
      δ * (normalizer w / (Fintype.card Ω : ℝ)) / maximum)
    stochastic P ∧ stationarity P (target w) ∧ 0 < c ∧
      (∀ x y, c * target w y ≤ P x y ∧ 0 < P x y) ∧
      (∀ t, totalVariation (iterate P ν t) (target w) ≤ (1-c)^t) ∧
      ∀ μ : Ω → ℝ, (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
        stationarity P μ → μ = target w := by
  dsimp only
  let π := target w
  let U : Ω → ℝ := fun _ => 1 / (Fintype.card Ω : ℝ)
  let Q := mix δ guided U
  let G := indMetropolis w Q
  let P (x y : Ω) := (1-γ) * localKernel x y + γ * G x y
  let m := (1-δ) * cGuide + δ * (normalizer w / (Fintype.card Ω : ℝ)) / maximum
  let c := γ * m
  change stochastic P ∧ stationarity P π ∧ 0 < c ∧
      (∀ x y, c * π y ≤ P x y ∧ 0 < P x y) ∧
      (∀ t, totalVariation (iterate P ν t) π ≤ (1-c)^t) ∧
      ∀ μ : Ω → ℝ, (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) → stationarity P μ → μ = π
  have hz := normalized_pos w hw
  have hπ (x : Ω) : 0 < π x := div_pos (hw x) hz
  have hp : ∑ x, π x = 1 := sum_target w hw
  have hN : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  have hM : 0 < maximum := (hw (Classical.arbitrary Ω)).trans_le (hmax _)
  have hδ' := sub_nonneg.mpr hδ.2
  have hγ' := sub_nonneg.mpr hγ.2
  have hm : 0 < m := add_pos_of_nonneg_of_pos
    (mul_nonneg hδ' hcGuide) (div_pos (mul_pos hδ.1 (div_pos hz hN)) hM)
  have hc : 0 < c := mul_pos hγ.1 hm
  have hU (y : Ω) : (normalizer w / (Fintype.card Ω : ℝ)) / maximum * π y ≤ U y := by
    have hle : w y / maximum ≤ 1 := (div_le_one hM).2 (hmax y)
    have he : (normalizer w / (Fintype.card Ω : ℝ)) / maximum * π y =
        (w y / maximum) * U y := by
      dsimp [π, target, U]
      field_simp
    rw [he]
    exact mul_le_of_le_one_left (div_nonneg zero_le_one hN.le) hle
  have hQ (y : Ω) : m * π y ≤ Q y := by
    calc
      _ = (1-δ) * (cGuide * π y) +
          δ * ((normalizer w / (Fintype.card Ω : ℝ)) / maximum * π y) := by
        dsimp [m]
        ring
      _ ≤ Q y := add_le_add (mul_le_mul_of_nonneg_left (hguide y) hδ')
        (mul_le_mul_of_nonneg_left (hU y) hδ.1.le)
  have hQpos (y : Ω) : 0 < Q y := (mul_pos hm (hπ y)).trans_le (hQ y)
  have hUsum : ∑ x, U x = 1 := by simp [U, hN.ne']
  have hQsum : ∑ x, Q x = 1 := by
    simp only [Q, mix, sum_add_distrib, ← mul_sum, hguidesum, hUsum, mul_one]
    ring
  obtain ⟨hG, hGstat, _⟩ := localBalance w (fun _ (_ : Unit) => 1)
    (fun _ _ z => Q z) hw (fun _ _ => zero_le_one) (by simp)
    (fun _ _ z => (hQpos z).le) (fun _ _ => hQsum)
  have hGminor (x y : Ω) : m * π y ≤ G x y := by
    have hprod : w y * (m * π x) = w x * (m * π y) := by
      dsimp only [π, target]
      ring
    have hflow : w x * (m * π y) ≤ w x * (Q y * acceptChance (w x) (w y) (Q y) (Q x)) := by
      rw [weighted_accept _ _ _ _ (hw x) (hQpos y).le (hw y).le (hQpos x).le]
      exact le_min (mul_le_mul_of_nonneg_left (hQ y) (hw x).le)
        (hprod ▸ mul_le_mul_of_nonneg_left (hQ x) (hw y).le)
    have hmass : m * π y ≤ acceptedMass w (fun _ (_ : Unit) => 1) (fun _ _ z => Q z) x y := by
      simpa [acceptedMass, choiceFlow] using (le_of_mul_le_mul_left hflow (hw x))
    have hrest : 0 ≤ (if x = y then
        1 - ∑ z, acceptedMass w (fun _ (_ : Unit) => 1) (fun _ _ v => Q v) x z else 0) := by
      split_ifs
      · apply sub_nonneg.mpr
        calc
          _ = ∑ z, Q z * acceptChance (w x) (w z) (Q z) (Q x) := by simp [acceptedMass, choiceFlow]
          _ ≤ ∑ z, Q z := sum_le_sum (fun z _ => mul_le_of_le_one_right (hQpos z).le (min_le_left ..))
          _ = 1 := hQsum
      · rfl
    exact hmass.trans (le_add_of_nonneg_right hrest)
  have hP : stochastic P := by
    constructor
    · intro x y
      exact add_nonneg (mul_nonneg hγ' (hl.1 x y)) (mul_nonneg hγ.1.le (hG.1 x y))
    · intro x
      simp only [P, sum_add_distrib, ← mul_sum, hl.2, show ∑ y, G x y = 1 from hG.2 x, mul_one]
      ring
  have hstat : stationarity P π := by
    intro y
    calc
      _ = (1-γ) * (∑ x, π x * localKernel x y) + γ * (∑ x, π x * G x y) := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro x _
        dsimp only [P]
        ring
      _ = π y := by
        have hsG : ∑ x, π x * G x y = π y := hGstat y
        rw [hstationary y, hsG]
        change (1 - γ) * π y + γ * π y = π y
        ring
  have hminor (x y : Ω) : c * π y ≤ P x y := by
    rw [show c * π y = γ * (m * π y) from mul_assoc _ _ _]
    exact (mul_le_mul_of_nonneg_left (hGminor x y) hγ.1.le).trans
      (le_add_of_nonneg_left (mul_nonneg hγ' (hl.1 x y)))
  have hc1 : c ≤ 1 := by
    let x := Classical.arbitrary Ω
    have h := sum_le_sum (fun y (_ : y ∈ (univ : Finset Ω)) => hminor x y)
    rwa [← mul_sum, hp, mul_one, hP.2] at h
  obtain ⟨hbound, huniq⟩ := geometric_minorization P π ν c hP
    (fun x => (hπ x).le) hp hstat hν hνsum hc hc1 hminor
  exact ⟨hP, hstat, hc, fun x y => ⟨hminor x y, (mul_pos hc (hπ y)).trans_le (hminor x y)⟩,
    hbound, huniq⟩

/-- Theorem 3, telescoping the successive guided edge probabilities. -/
theorem continuationIdentity {U : Type*}
    (children : U → Finset U) (h : U → ℝ) (path : ℕ → U)
    (d : ℕ) (wFinal : ℝ) (hh : ∀ u, 0 < h u)
    (hpath : ∀ k < d, path (k+1) ∈ children (path k)) :
    wFinal / guidedProbability children h path d =
      (wFinal / h (path d)) * h (path 0) *
        ∏ k ∈ Finset.range d, residual children h (path k) := by
  have hc (k : ℕ) (hk : k < d) : 0 < childrenMass children h (path k) := by
    exact sum_pos' (fun u _ => (hh u).le) ⟨path (k+1), hpath k hk, hh _⟩
  have hproduct : guidedProbability children h path d *
      (h (path 0) * ∏ k ∈ range d, residual children h (path k)) = h (path d) := by
    induction d with
    | zero => simp [guidedProbability]
    | succ d ih =>
      have hprev := ih (fun k hk => hpath k (by omega)) (fun k hk => hc k (by omega))
      simp only [guidedProbability, prod_range_succ] at hprev ⊢
      rw [PSASampling.residual]
      have hd := (hc d (by omega)).ne'
      field_simp [hd, (hh (path d)).ne']
      linear_combination h (path (d + 1)) * hprev
  have hp : guidedProbability children h path d ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hproduct
    exact (hh _).ne' hproduct.symm
  apply (div_eq_iff hp).2
  symm
  calc
    ((wFinal / h (path d)) * h (path 0) *
          ∏ k ∈ range d, PSASampling.residual children h (path k)) *
        guidedProbability children h path d = (wFinal / h (path d)) *
          (guidedProbability children h path d *
            (h (path 0) * ∏ k ∈ range d, residual children h (path k))) := by ring
    _ = wFinal := by rw [hproduct, div_mul_cancel₀ _ (hh _).ne']

/-- Theorem 3, certified rejection envelope and proposal lower bound. -/
theorem continuationCertificate {Ω U : Type*} [Fintype Ω]
    (children : U → Finset U) (h : U → ℝ) (paths : Ω → ℕ → U)
    (base : U) (w : Ω → ℝ) (d : ℕ) (a b : ℝ) (lo hi : ℕ → ℝ)
    (hh : ∀ u, 0 < h u) (hw : ∀ x, 0 < w x)
    (hbase : ∀ x, paths x 0 = base)
    (hpath : ∀ x k, k < d → paths x (k+1) ∈ children (paths x k))
    (ha : 0 < a) (ht : ∀ x, a ≤ w x / h (paths x d) ∧ w x / h (paths x d) ≤ b)
    (hlo : ∀ k < d, 0 < lo k)
    (hr : ∀ x k, k < d →
      lo k ≤ residual children h (paths x k) ∧ residual children h (paths x k) ≤ hi k)
    (hsum : ∑ x, guidedProbability children h (paths x) d = 1) :
    let M := b * h base * ∏ k ∈ Finset.range d, hi k
    let c := (a / b) * ∏ k ∈ Finset.range d, lo k / hi k
    (∀ x, w x / guidedProbability children h (paths x) d ≤ M ∧
      c * target w x ≤ guidedProbability children h (paths x) d ∧
      guidedProbability children h (paths x) d ≤ target w x / c) ∧
      c ≤ normalizer w / M := by
  dsimp only
  let Q (x : Ω) := guidedProbability children h (paths x) d
  let m := a * h base * ∏ k ∈ range d, lo k
  let M := b * h base * ∏ k ∈ range d, hi k
  change (∀ x, w x / Q x ≤ M ∧
    ((a / b) * ∏ k ∈ range d, lo k / hi k) * target w x ≤ Q x ∧
    Q x ≤ target w x / ((a / b) * ∏ k ∈ range d, lo k / hi k)) ∧
      (a / b) * (∏ k ∈ range d, lo k / hi k) ≤ normalizer w / M
  by_cases he : Nonempty Ω
  · let _ := he
    let x₀ := Classical.choice he
    have hb : 0 < b := ha.trans_le ((ht x₀).1.trans (ht x₀).2)
    have hhi (k : ℕ) (hk : k ∈ range d) : 0 < hi k :=
      (hlo k (mem_range.mp hk)).trans_le
        ((hr x₀ k (mem_range.mp hk)).1.trans (hr x₀ k (mem_range.mp hk)).2)
    have hm : 0 < m := mul_pos (mul_pos ha (hh _))
      (prod_pos (fun k hk => hlo k (mem_range.mp hk)))
    have hM : 0 < M := mul_pos (mul_pos hb (hh _)) (prod_pos hhi)
    have hz : 0 < normalizer w := normalized_pos w hw
    have hq (x : Ω) : 0 < Q x := by
      apply prod_pos
      intro k hk
      apply div_pos (hh _)
      exact sum_pos' (fun u _ => (hh u).le) ⟨_, hpath x k (mem_range.mp hk), hh _⟩
    have hratio : (a / b) * (∏ k ∈ range d, lo k / hi k) = m / M := by
      rw [prod_div_distrib]
      dsimp [m, M]
      field_simp [(hh base).ne']
    rw [hratio]
    have hbds (x : Ω) : m ≤ w x / Q x ∧ w x / Q x ≤ M := by
      rw [show Q x = guidedProbability children h (paths x) d from rfl,
        continuationIdentity children h (paths x) d (w x) hh (hpath x), hbase x]
      refine ⟨?_, ?_⟩
      · apply mul_le_mul (mul_le_mul_of_nonneg_right (ht x).1 (hh _).le)
        · apply prod_le_prod₀
          · intro k hk
            exact (hlo k (mem_range.mp hk)).le
          · intro k hk
            exact (hr x k (mem_range.mp hk)).1
        · exact prod_nonneg (fun k hk => (hlo k (mem_range.mp hk)).le)
        · exact mul_nonneg (div_nonneg (hw x).le (hh _).le) (hh _).le
      · apply mul_le_mul (mul_le_mul_of_nonneg_right (ht x).2 (hh _).le)
        · apply prod_le_prod₀
          · intro k hk
            exact ((hlo k (mem_range.mp hk)).trans_le (hr x k (mem_range.mp hk)).1).le
          · intro k hk
            exact (hr x k (mem_range.mp hk)).2
        · exact prod_nonneg (fun k hk =>
            ((hlo k (mem_range.mp hk)).trans_le (hr x k (mem_range.mp hk)).1).le)
        · exact mul_nonneg hb.le (hh _).le
    have hsumQ : ∑ x, Q x = 1 := hsum
    have hscaled (x : Ω) : m * Q x ≤ w x ∧ w x ≤ M * Q x :=
      ⟨(le_div_iff₀ (hq x)).mp (hbds x).1, (div_le_iff₀ (hq x)).mp (hbds x).2⟩
    have hzm : m ≤ normalizer w := by
      have hle := sum_le_sum (fun x (_ : x ∈ (univ : Finset Ω)) => (hscaled x).1)
      rwa [← mul_sum, hsumQ, mul_one] at hle
    have hzM : normalizer w ≤ M := by
      have hle := sum_le_sum (fun x (_ : x ∈ (univ : Finset Ω)) => (hscaled x).2)
      rwa [← mul_sum, hsumQ, mul_one] at hle
    refine ⟨fun x => ⟨(hbds x).2, ?_, ?_⟩, div_le_div_of_nonneg_right hzm hM.le⟩
    · have h1 : m / M ≤ normalizer w / M := div_le_div_of_nonneg_right hzm hM.le
      have h2 := mul_le_mul_of_nonneg_right h1 (div_nonneg (hw x).le hz.le)
      have h3 : normalizer w / M * (w x / normalizer w) = w x / M := by field_simp
      rw [h3] at h2
      exact h2.trans ((div_le_iff₀ hM).2 (by simpa [mul_comm] using (hscaled x).2))
    · have h1 : Q x ≤ w x / m := (le_div_iff₀ hm).2 (by simpa [mul_comm] using (hscaled x).1)
      refine h1.trans ?_
      have h2 := div_le_div_of_nonneg_left (hw x).le hz hzM
      have h3 := mul_le_mul_of_nonneg_right h2 (div_nonneg hM.le hm.le)
      have h4 : w x / M * (M / m) = w x / m := by field_simp
      rw [h4] at h3
      simpa [target, div_div_eq_mul_div, mul_div_assoc] using h3
  · let _ : IsEmpty Ω := not_nonempty_iff.mp he
    simp at hsum

/-- Core law, expressed using the common size of every restriction fiber. -/
theorem taxonCoreLaw {Ω U : Type*} [Fintype Ω] [Fintype U]
    (core : Ω → U) (g : U → ℝ) (w : Ω → ℝ) (count : ℕ) (a b : ℝ)
    (hcount : 0 < count)
    [DecidableEq U]
    (hfiber : ∀ u, (Finset.univ.filter fun x => core x = u).card = count)
    (hg : ∀ u, 0 < g u) (ha : 0 < a)
    (hweights : ∀ x, a * g (core x) ≤ w x ∧ w x ≤ b * g (core x)) :
    let q := fun x => g (core x) / ((count : ℝ) * normalizer g)
    (∀ x, (a / b) * target w x ≤ q x) ∧
      ((∀ x, w x = g (core x)) → ∀ x, q x = target w x) := by
  dsimp only
  have hsum : ∑ x, g (core x) = (count : ℝ) * normalizer g := by
    calc
      _ = ∑ u, ∑ x ∈ univ.filter (fun x => core x = u), g (core x) :=
        (sum_fiberwise univ core (fun x => g (core x))).symm
      _ = _ := by
        rw [normalizer, mul_sum]
        apply sum_congr rfl
        intro u _
        calc
          _ = ∑ _x ∈ (univ : Finset Ω).filter (fun x => core x = u), g u := by
            apply sum_congr rfl
            intro x hx
            rw [(mem_filter.mp hx).2]
          _ = _ := by simp [hfiber, nsmul_eq_mul]
  by_cases he : Nonempty Ω
  · let _ := he
    let _ : Nonempty U := ⟨core (Classical.choice he)⟩
    let C : ℝ := (count : ℝ) * normalizer g
    have hC : 0 < C := mul_pos (by exact_mod_cast hcount) (normalized_pos g hg)
    have hw (x : Ω) : 0 < w x := (mul_pos ha (hg _)).trans_le (hweights x).1
    have hz : 0 < normalizer w := normalized_pos w hw
    have hza : a * C ≤ normalizer w := by
      rw [show C = ∑ x, g (core x) from hsum.symm, mul_sum]
      exact sum_le_sum (fun x _ => (hweights x).1)
    have hb : 0 < b := by
      obtain ⟨x⟩ := he
      exact pos_of_mul_pos_left ((hw x).trans_le (hweights x).2) (hg _).le
    constructor
    · intro x
      change a / b * (w x / normalizer w) ≤ g (core x) / C
      have hwb : w x / b ≤ g (core x) := (div_le_iff₀ hb).2 (by simpa [mul_comm] using (hweights x).2)
      have hnorm : a / normalizer w ≤ 1 / C := (div_le_div_iff₀ hz hC).2 (by simpa using hza)
      calc
        _ = (w x / b) * (a / normalizer w) := by ring
        _ ≤ g (core x) * (1 / C) :=
          mul_le_mul hwb hnorm (div_nonneg ha.le hz.le) (hg _).le
        _ = _ := by ring
    · intro h x
      change g (core x) / C = w x / normalizer w
      have hn : normalizer w = C := by simpa only [normalizer, h] using (show ∑ x, g (core x) = C from hsum)
      rw [h, hn]
  · let _ : IsEmpty Ω := not_nonempty_iff.mp he
    simp

/-- Successful independent proposals have the normalized target law. -/
theorem guidedRejection {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (w q : Ω → ℝ) (M : ℝ) (hw : ∀ x, 0 < w x) (hq : ∀ x, 0 < q x)
    (hM : 0 < M) (henvelope : ∀ x, w x / q x ≤ M) :
    let accepted (x : Ω) := q x * (w x / (M * q x))
    (∀ x, 0 ≤ w x / (M * q x) ∧ w x / (M * q x) ≤ 1) ∧
      (∑ x, accepted x) = normalizer w / M ∧
      (∀ x, accepted x / (∑ y, accepted y) = target w x) := by
  dsimp only
  have hmass (x : Ω) : q x * (w x / (M * q x)) = w x / M := by
    field_simp [(hq x).ne']
  have hsum : ∑ x, q x * (w x / (M * q x)) = normalizer w / M := by
    simp only [hmass, ← sum_div, normalizer]
  refine ⟨fun x => ⟨(div_pos (hw x) (mul_pos hM (hq x))).le, ?_⟩, hsum, ?_⟩
  · apply (div_le_one (mul_pos hM (hq x))).2
    exact (div_le_iff₀ (hq x)).1 (henvelope x)
  · intro x
    rw [hmass, hsum, target]
    field_simp [(normalized_pos w hw).ne']

/-- The ordered-history cardinality once the edge histories are identified with the completion fiber. -/
theorem orderedHistoryCard {Ω : Type*} [Fintype Ω] (s d : ℕ)
    (history : Ω ≃ ((i : Fin d) → Fin (2 * (s + i.val) - 3))) :
    Fintype.card Ω = ∏ i : Fin d, (2 * (s + i.val) - 3) := by
  calc
    _ = Fintype.card ((i : Fin d) → Fin (2 * (s + i.val) - 3)) := Fintype.card_congr history
    _ = _ := by simp [Fintype.card_pi]

end PSASamplingChallenge
