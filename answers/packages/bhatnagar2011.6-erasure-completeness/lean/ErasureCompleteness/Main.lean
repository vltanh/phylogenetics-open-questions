import ErasureCompleteness.Defs

set_option autoImplicit false

namespace ErasureCompleteness

open Filter
open scoped BigOperators Classical Topology

private theorem common_le {A Y : Type} [Fintype A] [Nonempty A]
    (W : A → Y → ℝ) (a : A) (y : Y) : commonMass W y ≤ W a y :=
  Finset.inf'_le _ (Finset.mem_univ a)

private theorem le_common {A Y : Type} [Fintype A] [Nonempty A]
    (W : A → Y → ℝ) (y : Y) {r : ℝ} (h : ∀ a, r ≤ W a y) :
    r ≤ commonMass W y :=
  Finset.le_inf' _ _ fun a _ => h a

private theorem common_attained {A Y : Type} [Fintype A] [Nonempty A]
    (W : A → Y → ℝ) (y : Y) : ∃ a, commonMass W y = W a y := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun a => W a y)
  exact ⟨a, ha⟩

private theorem erased_comp {A Y : Type} [Fintype A]
    (K : Option A → Y → ℝ) (s : ℝ) (a : A) (y : Y) :
    composition (erase s) K a y = (1 - s) * K none y + s * K (some a) y := by
  classical
  unfold composition
  rw [Fintype.sum_option]
  simp [erase, ite_mul]

theorem exact_erasure_retention {A Y : Type} [Fintype A] [Nonempty A] [Fintype Y]
    (W : A → Y → ℝ) (hW : stochastic W) (s : ℝ) (hs : 0 ≤ s ∧ s ≤ 1) :
    degraded W (erase s) ↔ retention W ≤ s := by
  classical
  constructor
  · rintro ⟨K, hK, eq⟩
    have point (y : Y) : (1 - s) * K none y ≤ commonMass W y := by
      apply le_common W y
      intro a
      rw [eq, erased_comp]
      exact le_add_of_nonneg_right (mul_nonneg hs.1 (hK.1 _ _))
    have total := Finset.sum_le_sum (s := (Finset.univ : Finset Y)) (fun y _ => point y)
    rw [← Finset.mul_sum, hK.2 none, mul_one] at total
    unfold retention
    linarith
  · intro bound
    let a₀ : A := Classical.choice ‹Nonempty A›
    let mass := ∑ y : Y, commonMass W y
    have cm (y : Y) : 0 ≤ commonMass W y := le_common W y (fun a => hW.1 a y)
    have massNonneg : 0 ≤ mass := Finset.sum_nonneg fun y _ => cm y
    have massUpper : mass ≤ 1 := by
      rw [← hW.2 a₀]
      exact Finset.sum_le_sum fun y _ => common_le W a₀ y
    have enough : 1 - s ≤ mass := by
      change 1 - mass ≤ s at bound
      linarith
    let base (y : Y) := if mass = 0 then W a₀ y else commonMass W y / mass
    have baseNonneg (y : Y) : 0 ≤ base y := by
      by_cases zero : mass = 0
      · simpa [base, zero] using hW.1 a₀ y
      · simpa [base, zero] using div_nonneg (cm y) massNonneg
    have baseTotal : ∑ y, base y = 1 := by
      by_cases zero : mass = 0
      · simp [base, zero, hW.2 a₀]
      · simp only [base, ite_eq_right zero, ← Finset.sum_div]
        exact div_self zero
    have room (a : A) (y : Y) : (1-s) * base y ≤ W a y := by
      by_cases zero : mass = 0
      · have sOne : s = 1 := by linarith [hs.2, enough]
        simp [sOne, hW.1 a y]
      · have mpos : 0 < mass := lt_of_le_of_ne massNonneg (Ne.symm zero)
        simp only [base, ite_eq_right zero]
        calc
          _ = (1-s) / mass * commonMass W y := by ring
          _ ≤ 1 * commonMass W y :=
            mul_le_mul_of_nonneg_right ((div_le_one mpos).mpr enough) (cm y)
          _ ≤ _ := by simpa using common_le W a y
    let tail (a : A) (y : Y) := if s = 0 then W a y else (W a y - (1 - s) * base y) / s
    have tailNonneg (a : A) (y : Y) : 0 ≤ tail a y := by
      by_cases sz : s = 0
      · simpa [tail, sz] using hW.1 a y
      · simpa [tail, sz] using div_nonneg (sub_nonneg.mpr (room a y)) hs.1
    have tailTotal (a : A) : ∑ y, tail a y = 1 := by
      by_cases sz : s = 0
      · simp [tail, sz, hW.2 a]
      · simp only [tail, ite_eq_right sz, ← Finset.sum_div, Finset.sum_sub_distrib,
          ← Finset.mul_sum, hW.2 a, baseTotal, mul_one, sub_sub_cancel, div_self sz]
    let K : Option A → Y → ℝ := fun k => k.elim base tail
    refine ⟨K, ⟨?_, ?_⟩, ?_⟩
    · intro k y
      cases k with
      | none => exact baseNonneg y
      | some a => exact tailNonneg a y
    · intro k
      cases k with
      | none => exact baseTotal
      | some a => exact tailTotal a
    · intro a y
      rw [erased_comp]
      change W a y = (1-s)*base y + s*tail a y
      by_cases sz : s = 0
      · have massOne : mass = 1 := by linarith
        have minEq (z : Y) : commonMass W z = W a z := by
          have sums : ∑ z, commonMass W z = ∑ z, W a z := massOne.trans (hW.2 a).symm
          exact (Finset.sum_eq_sum_iff_of_le (fun z _ => common_le W a z)).mp sums z (Finset.mem_univ z)
        simp [sz, base, massOne, minEq]
      · simp only [tail, ite_eq_right sz]
        field_simp [sz]
        ring

private theorem observation_nonneg {A Y : Type} [Fintype A] [Fintype Y]
    (prior : A → ℝ) (W : A → Y → ℝ) (hp : ∀ a, 0 < prior a) (hW : stochastic W) (y : Y) :
    0 ≤ observationMass prior W y := by
  exact Finset.sum_nonneg fun a _ => mul_nonneg (hp a).le (hW.1 a y)

private theorem observation_zero_rows {A Y : Type} [Fintype A] [Fintype Y]
    (prior : A → ℝ) (W : A → Y → ℝ) (hp : ∀ a, 0 < prior a) (hW : stochastic W)
    (y : Y) (h : observationMass prior W y = 0) (a : A) :
    W a y = 0 := by
  have someTerm : prior a * W a y ≤ observationMass prior W y :=
    Finset.single_le_sum (fun j _ => mul_nonneg (hp j).le (hW.1 j y)) (Finset.mem_univ a)
  rw [h] at someTerm
  have term := le_antisymm someTerm (mul_nonneg (hp a).le (hW.1 a y))
  exact (mul_eq_zero.mp term).resolve_left (hp a).ne'

private theorem weighted_posterior {A Y : Type} [Fintype A] [Fintype Y]
    (prior : A → ℝ) (W : A → Y → ℝ) (hp : ∀ a, 0 < prior a) (hW : stochastic W)
    (a : A) (y : Y) :
    observationMass prior W y * posterior prior W y a = prior a * W a y := by
  unfold posterior
  by_cases zero : observationMass prior W y = 0
  · rw [ite_eq_left zero, zero, observation_zero_rows prior W hp hW y zero a, zero_mul, mul_zero]
  · rw [ite_eq_right zero]
    field_simp

theorem posterior_retention {A Y : Type} [Fintype A] [Nonempty A] [Fintype Y]
    (prior : A → ℝ) (hprior : ∀ x, 0 < prior x) (hsum : ∑ x : A, prior x = 1)
    (W : A → Y → ℝ) (hW : stochastic W) :
    retention W = ∑ y : Y, observationMass prior W y * posteriorCost prior (posterior prior W y) := by
  classical
  have total : ∑ y, observationMass prior W y = 1 := by
    unfold observationMass
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hW.2, mul_one]
    exact hsum
  have point (y : Y) :
      commonMass W y = observationMass prior W y *
        (Finset.univ.inf' Finset.univ_nonempty fun a => posterior prior W y a / prior a) := by
    let g (a : A) := posterior prior W y a / prior a
    have rewrite (a : A) : W a y = observationMass prior W y * g a := by
      dsimp only [g]
      rw [← mul_div_assoc, weighted_posterior prior W hprior hW]
      field_simp [(hprior a).ne']
    apply le_antisymm
    · obtain ⟨a, _, fa⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty g
      change commonMass W y ≤ observationMass prior W y * Finset.univ.inf' _ g
      rw [fa, ← rewrite]
      exact common_le W a y
    · apply le_common W y
      intro a
      rw [rewrite a]
      exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ a))
        (observation_nonneg prior W hprior hW y)
  unfold retention posteriorCost
  simp_rw [mul_sub, mul_one, ← point, Finset.sum_sub_distrib, total]

theorem retention_under_garbling {A Y Z : Type} [Fintype A] [Nonempty A] [Fintype Y] [Fintype Z]
    (W : A → Z → ℝ) (U : A → Y → ℝ) (h : degraded W U) :
    retention W ≤ retention U := by
  obtain ⟨K, hK, eq⟩ := h
  have each (z : Z) : ∑ y, commonMass U y * K y z ≤ commonMass W z := by
    apply le_common W z
    intro a
    rw [eq, composition]
    exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (common_le U a y) (hK.1 _ _)
  have total := Finset.sum_le_sum (s := (Finset.univ : Finset Z)) (fun z _ => each z)
  rw [Finset.sum_comm] at total
  simp_rw [← Finset.mul_sum, hK.2, mul_one] at total
  unfold retention
  linarith


private theorem coupling_zero {Y Z : Type} [Fintype Z]
    (γ : Y → Z → ℝ) (hγ : ∀ y z, 0 ≤ γ y z) (y : Y) (z : Z)
    (zero : ∑ j, γ y j = 0) : γ y z = 0 := by
  have hz : γ y z ≤ ∑ j, γ y j :=
    Finset.single_le_sum (fun j _ => hγ y j) (Finset.mem_univ z)
  exact le_antisymm (zero ▸ hz) (hγ y z)

theorem survey_retention_bound {A Y Z : Type} [Fintype A] [Nonempty A]
    [Fintype Y] [Fintype Z] (prior : A → ℝ) (hp : ∀ a, 0 < prior a)
    (_hps : ∑ a : A, prior a = 1)
    (W : A → Y → ℝ) (T : A → Z → ℝ) (hW : stochastic W) (hT : stochastic T)
    (γ : Y → Z → ℝ) (hγ : ∀ y z, 0 ≤ γ y z)
    (_hrows : ∀ y, ∑ z : Z, γ y z = observationMass prior W y)
    (hcols : ∀ z, ∑ y : Y, γ y z = observationMass prior T z)
    (hbary : ∀ y a, (∑ z : Z, γ y z * posterior prior T z a) =
      observationMass prior W y * posterior prior W y a) :
    retention W ≤ retention T := by
  classical
  let a₀ : A := Classical.choice ‹Nonempty A›
  let K (z : Z) (y : Y) :=
    if observationMass prior T z = 0 then W a₀ y else γ y z / observationMass prior T z
  apply retention_under_garbling W T
  refine ⟨K, ⟨?_, ?_⟩, ?_⟩
  · intro z y
    by_cases zero : observationMass prior T z = 0
    · simpa [K, zero] using hW.1 a₀ y
    · simp only [K, ite_eq_right zero]
      exact div_nonneg (hγ y z) (observation_nonneg prior T hp hT z)
  · intro z
    by_cases zero : observationMass prior T z = 0
    · simp [K, zero, hW.2]
    · simp only [K, ite_eq_right zero, ← Finset.sum_div, hcols, div_self zero]
  · intro a y
    have point (z : Z) :
        γ y z * posterior prior T z a = prior a * (T a z * K z y) := by
      by_cases zero : observationMass prior T z = 0
      · have γzero := coupling_zero (fun z y => γ y z) (fun z y => hγ y z) z y
          ((hcols z).trans zero)
        simp [γzero, observation_zero_rows prior T hp hT z zero a]
      · simp only [K, posterior, ite_eq_right zero]
        ring
    apply (mul_right_inj' (hp a).ne').mp
    calc
      prior a * W a y = observationMass prior W y * posterior prior W y a :=
        (weighted_posterior prior W hp hW a y).symm
      _ = ∑ z, γ y z * posterior prior T z a := (hbary y a).symm
      _ = prior a * composition T K a y := by
        unfold composition
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ => point z

theorem independent_cutset_garbling {A I X Y : Type} [Fintype A] [Nonempty A]
    [Fintype I] [DecidableEq I] [Fintype Y]
    (top : X → (I → A) → ℝ) (_htop : stochastic top)
    (W : I → A → Y → ℝ) (hW : ∀ i, stochastic (W i))
    (s : ℝ) (hs : 0 ≤ s ∧ s ≤ 1) (hsmall : ∀ i, retention (W i) ≤ s) :
    degraded (cutsetProduct top W) (cutsetProduct top (fun _ => erase s)) := by
  classical
  choose K hK eq using fun i => (exact_erasure_retention (W i) (hW i) s hs).mpr (hsmall i)
  let productK (ins : I → Option A) (outs : I → Y) := ∏ i, K i (ins i) (outs i)
  refine ⟨productK, ⟨?_, ?_⟩, ?_⟩
  · intro ins outs
    exact Finset.prod_nonneg fun i _ => (hK i).1 _ _
  · intro ins
    unfold productK
    rw [← Fintype.prod_sum]
    simp [fun i => (hK i).2 (ins i)]
  · intro x outs
    unfold cutsetProduct composition productK
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro labels _
    calc
      _ = top x labels * ∏ i, composition (erase s) (K i) (labels i) (outs i) := by
        apply congrArg (top x labels * ·)
        simp_rw [← eq]
      _ = ∑ marks : I → Option A,
          top x labels * (∏ i, erase s (labels i) (marks i)) * ∏ i, K i (marks i) (outs i) := by
        simp only [composition, Fintype.prod_sum, Finset.mul_sum, Finset.prod_mul_distrib, mul_assoc]

theorem finite_resolution_certificate {A : Type} [Fintype A] [Nonempty A]
    (d : ℕ) (_hd : 2 ≤ d) (m s : ℝ) (_hm : 0 < m) (hs : 0 < s)
    (actual : ℕ → ℝ) (estimate : ℕ → ℕ → ℝ)
    (hzero : Tendsto actual atTop (𝓝 0))
    (hbound : ∀ h M : ℕ, 0 < M →
      actual h ≤ estimate h M ∧
      estimate h M ≤ actual h + (Fintype.card A : ℝ) *
        gridError d h (1 / (2*m*(M : ℝ)))) :
    ∃ h M : ℕ, 0 < M ∧ estimate h M < s := by
  have eventual := hzero.eventually_lt_const (show 0 < s / 2 by linarith)
  obtain ⟨h, hh⟩ := eventually_atTop.mp eventual
  have small : actual h < s / 2 := hh h le_rfl
  let amount := (Fintype.card A : ℝ) * (∑ j ∈ Finset.range h, (d : ℝ)^j) / (2*m)
  obtain ⟨M, large⟩ := exists_nat_gt (max 0 (amount / (s / 2)))
  have Mreal : (0 : ℝ) < M := lt_of_le_of_lt (le_max_left _ _) large
  have Mpos : 0 < M := by exact_mod_cast Mreal
  have accuracy : amount / (M : ℝ) < s / 2 := by
    apply (div_lt_iff₀ Mreal).mpr
    rw [mul_comm]
    exact (div_lt_iff₀ (by linarith : 0 < s / 2)).mp
      (lt_of_le_of_lt (le_max_right _ _) large)
  have scale : (Fintype.card A : ℝ) * gridError d h (1 / (2*m*(M : ℝ))) =
      amount / (M : ℝ) := by
    unfold gridError amount
    ring
  refine ⟨h, M, Mpos, ?_⟩
  have upper := (hbound h M Mpos).2
  rw [scale] at upper
  linarith

theorem hard_constraint_contraction :
    examplePolynomial (1/5) = (73/80 : ℝ) * (1/5) := by
  norm_num [examplePolynomial]


theorem grid_step_garbling_error {A Y Z : Type} [Fintype A]
    [Fintype Y] [Fintype Z] (prior : A → ℝ) (m η : ℝ)
    (hm : 0 < m) (hprior : ∀ a, m ≤ prior a) (hps : ∑ a : A, prior a = 1)
    (W : A → Y → ℝ) (T : A → Z → ℝ) (hW : stochastic W) (hT : stochastic T)
    (γ : Y → Z → ℝ) (hγ : ∀ y z, 0 ≤ γ y z)
    (hrows : ∀ y, ∑ z : Z, γ y z = observationMass prior W y)
    (hcols : ∀ z, ∑ y : Y, γ y z = observationMass prior T z)
    (hclose : ∀ y z a, 0 < γ y z →
      |posterior prior W y a - posterior prior T z a| ≤ η) (_hη : 0 ≤ η) :
    ∃ K : Y → Z → ℝ, stochastic K ∧
      ∀ a, tv (T a) (composition W K a) ≤ η / (2 * m) := by
  classical
  have hp (a : A) : 0 < prior a := hm.trans_le (hprior a)
  have hA : Nonempty A := by
    by_contra empty
    have : IsEmpty A := not_nonempty_iff.mp empty
    simp at hps
  let a₀ : A := Classical.choice hA
  let K (y : Y) (z : Z) :=
    if observationMass prior W y = 0 then T a₀ z else γ y z / observationMass prior W y
  refine ⟨K, ⟨?_, ?_⟩, ?_⟩
  · intro y z
    by_cases zero : observationMass prior W y = 0
    · simpa [K, zero] using hT.1 a₀ z
    · simp only [K, ite_eq_right zero]
      exact div_nonneg (hγ y z) (observation_nonneg prior W hp hW y)
  · intro y
    by_cases zero : observationMass prior W y = 0
    · simp [K, zero, hT.2]
    · simp only [K, ite_eq_right zero, ← Finset.sum_div, hrows, div_self zero]
  · intro a
    have point (y : Y) (z : Z) :
        prior a * (W a y * K y z) = γ y z * posterior prior W y a := by
      by_cases zero : observationMass prior W y = 0
      · simp [coupling_zero γ hγ y z ((hrows y).trans zero),
          observation_zero_rows prior W hp hW y zero a]
      · simp only [K, posterior, ite_eq_right zero]
        ring
    have difference (z : Z) :
        prior a * (T a z - composition W K a z) =
          ∑ y, γ y z * (posterior prior T z a - posterior prior W y a) := by
      rw [mul_sub, ← weighted_posterior prior T hp hT a z, ← hcols z, Finset.sum_mul,
        composition, Finset.mul_sum]
      simp_rw [point, mul_sub, Finset.sum_sub_distrib]
    have pointNorm (z : Z) : prior a * |T a z - composition W K a z| ≤ ∑ y, γ y z * η := by
      rw [← abs_of_pos (hp a), ← abs_mul, difference]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro y _
      rw [abs_mul, abs_of_nonneg (hγ y z)]
      by_cases pos : 0 < γ y z
      · exact mul_le_mul_of_nonneg_left
          (by simpa [abs_sub_comm] using hclose y z a pos) (hγ y z)
      · have zero : γ y z = 0 := le_antisymm (le_of_not_gt pos) (hγ y z)
        simp [zero]
    have total : ∑ z, observationMass prior T z = 1 := by
      unfold observationMass
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hT.2, mul_one]
      exact hps
    have bound := Finset.sum_le_sum (s := (Finset.univ : Finset Z)) (fun z _ => pointNorm z)
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hcols, total, one_mul] at bound
    unfold tv
    have compare :
        m * (∑ z, |T a z - composition W K a z|) ≤
          prior a * (∑ z, |T a z - composition W K a z|) :=
      mul_le_mul_of_nonneg_right (hprior a) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by positivity : 0 < 2 * m)]
    linarith [compare.trans bound]

private theorem positive_part_total {Y : Type} [Fintype Y] (p q : Y → ℝ)
    (hp : ∑ y, p y = 1) (hq : ∑ y, q y = 1) :
    (∑ y, max (p y - q y) 0) = tv p q := by
  have piece (v : ℝ) : max v 0 = (v + |v|) / 2 := by
    by_cases sign : 0 ≤ v
    · rw [max_eq_left sign, abs_of_nonneg sign]
      ring
    · have sign' := (lt_of_not_ge sign).le
      rw [max_eq_right sign', abs_of_nonpos sign']
      ring
  simp_rw [piece, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib, hp, hq,
    sub_self, zero_add, tv]

theorem retention_row_error {A Y Z : Type} [Fintype A] [Nonempty A]
    [Fintype Y] [Fintype Z] (W : A → Y → ℝ) (T : A → Z → ℝ)
    (hW : stochastic W) (hT : stochastic T) (K : Y → Z → ℝ) (hK : stochastic K)
    (e : ℝ) (hrow : ∀ a, tv (T a) (composition W K a) ≤ e) :
    retention T ≤ retention W + (Fintype.card A : ℝ) * e := by
  classical
  let U := composition W K
  have usw (a : A) : ∑ z, U a z = 1 := by
    unfold U composition
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hK.2, mul_one]
    exact hW.2 a
  have contracted : retention U ≤ retention W :=
    retention_under_garbling U W ⟨K, hK, fun _ _ => rfl⟩
  have localBound (z : Z) : commonMass U z ≤
      commonMass T z + ∑ a : A, max (U a z - T a z) 0 := by
    obtain ⟨a, ha⟩ := common_attained T z
    calc
      commonMass U z ≤ U a z := common_le U a z
      _ ≤ T a z + max (U a z - T a z) 0 := by linarith [le_max_left (U a z - T a z) 0]
      _ ≤ _ := by
        rw [ha]
        apply add_le_add_right
        exact Finset.single_le_sum (fun j _ => le_max_right (U j z - T j z) 0) (Finset.mem_univ a)
  have total := Finset.sum_le_sum (s := (Finset.univ : Finset Z)) (fun z _ => localBound z)
  have loss : (∑ z, ∑ a : A, max (U a z - T a z) 0) ≤ (Fintype.card A : ℝ) * e := by
    rw [Finset.sum_comm]
    have times : (Fintype.card A : ℝ) * e = ∑ _a : A, e := by simp
    rw [times]
    apply Finset.sum_le_sum
    intro a _
    rw [positive_part_total (U a) (T a) (usw a) (hT.2 a)]
    simpa [U, tv, abs_sub_comm] using hrow a
  rw [Finset.sum_add_distrib] at total
  unfold retention at contracted ⊢
  linarith


private def exampleTable : ℕ → BinaryGrid → ℚ
  | 0 => ![1/3, 0, 0, 0, 0, 0, 2/3]
  | 1 => ![0, 0, 1/2, 0, 0, 0, 1/2]
  | 2 => ![0, 0, 9/32, 0, 5/16, 1/4, 5/32]
  | 3 => ![0, 0, 601/8192, 71/256, 1125/4096, 333/1024, 405/8192]
  | 4 => ![0, 0, 12960729/536870912, 4170609/16777216, 119851557/268435456,
            17764277/67108864, 8633365/536870912]
  | 5 => ![0, 0, 16762242604084249/2305843009213693952, 15122909177660045/72057594037927936,
            648589328897244645/1152921504606846976, 62310056420838501/288230376151711744,
            9488563763290965/2305843009213693952]
  | _ => 0

private theorem leaf_cast (i : BinaryGrid) : exampleLeaf ℝ i = (exampleLeaf ℚ i : ℝ) := by
  by_cases h : i.val = 0
  · simp [exampleLeaf, h]
  · by_cases h' : i.val = 6 <;> simp [exampleLeaf, h, h']

private theorem step_cast (f : BinaryGrid → ℚ) (i : BinaryGrid) :
    exampleStep ℝ (fun j => (f j : ℝ)) i = (exampleStep ℚ f i : ℝ) := by
  unfold exampleStep gridPosition
  push_cast
  rfl

private theorem retention_cast (f : BinaryGrid → ℚ) :
    gridRetention ℝ (fun j => (f j : ℝ)) = (gridRetention ℚ f : ℝ) := by
  unfold gridRetention gridPosition
  push_cast
  rfl

private theorem table_base (i : BinaryGrid) : exampleLeaf ℚ i = exampleTable 0 i := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem table_step (h : Fin 5) (i : BinaryGrid) :
    exampleStep ℚ (exampleTable h.val) i = exampleTable (h.val+1) i := by
  fin_cases h <;> fin_cases i <;> decide +kernel

private theorem checked_table (h : ℕ) (bound : h ≤ 5) (i : BinaryGrid) :
    exampleSurvey h i = (exampleTable h i : ℝ) := by
  induction h generalizing i with
  | zero => rw [exampleSurvey, leaf_cast, table_base]
  | succ h ih =>
    rw [exampleSurvey, show exampleSurvey h = (fun j => (exampleTable h j : ℝ))
      from funext fun j => ih (by omega) j, step_cast]
    exact_mod_cast table_step ⟨h, by omega⟩ i

theorem zero_entry_example :
    exampleRetention 5 < 17/100 ∧
    examplePolynomial (1/5) = (73/80 : ℝ) * (1/5) := by
  refine ⟨?_, hard_constraint_contraction⟩
  unfold exampleRetention
  rw [show exampleSurvey 5 = (fun j => (exampleTable 5 j : ℝ))
    from funext fun j => checked_table 5 le_rfl j, retention_cast]
  have exactBound : gridRetention ℚ (exampleTable 5) < 17/100 := by decide +kernel
  have casted : (gridRetention ℚ (exampleTable 5) : ℝ) < ((17/100 : ℚ) : ℝ) := by
    exact_mod_cast exactBound
  simpa using casted


theorem grid_error_closed_form (d h : ℕ) (hd : 2 ≤ d) (stepError : ℝ) :
    gridError d h stepError = stepError * (((d : ℝ)^h - 1) / ((d : ℝ) - 1)) := by
  have hd' : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  rw [gridError, geom_sum_eq hd'.ne']

theorem grid_error_from_recursion (d : ℕ) (stepError : ℝ) (e : ℕ → ℝ)
    (initial : e 0 ≤ 0) (step : ∀ h, e (h+1) ≤ d * e h + stepError) (h : ℕ) :
    e h ≤ gridError d h stepError := by
  induction h with
  | zero => simpa [gridError] using initial
  | succ h ih =>
    calc
      _ ≤ d * e h + stepError := step h
      _ ≤ d * gridError d h stepError + stepError := by
        have compare := mul_le_mul_of_nonneg_left ih (show (0 : ℝ) ≤ d by positivity)
        linarith
      _ = _ := by
        unfold gridError
        rw [Finset.sum_range_succ']
        simp_rw [pow_succ', ← Finset.mul_sum, pow_zero]
        ring

end ErasureCompleteness
