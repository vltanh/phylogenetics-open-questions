module
public import RareStateSelection.Selection
public noncomputable section

namespace RareStateSelection

private theorem affinity_identity {Ω : Type} [Fintype Ω] (P R : Ω → ℝ)
    (hP : probabilityVector P) (hR : probabilityVector R) :
    (∑ x, Real.sqrt (P x) * Real.sqrt (R x)) = 1 - squaredHellinger P R / 2 := by
  unfold squaredHellinger
  have pointwise (x : Ω) :
      (Real.sqrt (P x) - Real.sqrt (R x)) ^ 2 =
        P x + R x - 2 * (Real.sqrt (P x) * Real.sqrt (R x)) := by
    nlinarith [Real.sq_sqrt (hP.1 x), Real.sq_sqrt (hR.1 x)]
  simp_rw [pointwise, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hP.2, hR.2]
  ring

private theorem affinity_iid {Ω : Type} [Fintype Ω] (P R : Ω → ℝ)
    (hP : probabilityVector P) (hR : probabilityVector R) (k : ℕ) :
    (∑ x : Fin k → Ω, Real.sqrt (iidLaw P x) * Real.sqrt (iidLaw R x)) =
      (1 - squaredHellinger P R / 2) ^ k := by
  rw [← affinity_identity P R hP hR, ← sum_iidLaw]
  congr 1
  funext x
  unfold iidLaw
  rw [Real.sqrt_prod _ (fun i _ => hP.1 (x i)),
    Real.sqrt_prod _ (fun i _ => hR.1 (x i)), Finset.prod_mul_distrib]

/-- The single-law likelihood event is bounded by its independent-site affinity. -/
private theorem single_likelihood_bound {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (P R : Ω → ℝ) (hP : probabilityVector P) (hR : probabilityVector R)
    (sigma : ℝ) (positive : 0 < sigma) (k : ℕ) (sep : (3*sigma/4)^2 ≤ squaredHellinger P R) :
    (∑ x : Fin k → Ω,
      if Real.exp (-(k:ℝ)*sigma^2*(3/32)) * iidLaw P x ≤ iidLaw R x
        then iidLaw P x else 0) ≤ Real.exp (-(k:ℝ)*sigma^2/8) := by
  let A := (k:ℝ)*sigma^2*(3/64)
  have factor : Real.exp (-A) * Real.exp (-A) = Real.exp (-(k:ℝ)*sigma^2*(3/32)) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [A]
    ring
  have single (x : Fin k → Ω) :
      (if Real.exp (-(k:ℝ)*sigma^2*(3/32)) * iidLaw P x ≤ iidLaw R x
        then iidLaw P x else 0) ≤
        Real.exp A * (Real.sqrt (iidLaw P x) * Real.sqrt (iidLaw R x)) := by
    have hp := (iid_probability P hP k).1 x
    have hr := (iid_probability R hR k).1 x
    split
    · rename_i hevent
      have hprod : 0 ≤ Real.exp (-A) * Real.sqrt (iidLaw P x) := by positivity
      have hs : Real.exp (-A) * Real.sqrt (iidLaw P x) ≤ Real.sqrt (iidLaw R x) := by
        rw [← Real.sqrt_sq hprod]
        apply Real.sqrt_le_sqrt
        rwa [mul_pow, Real.sq_sqrt hp, sq, factor]
      have hm := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (iidLaw P x))
      have hm' : Real.exp (-A) * iidLaw P x ≤
          Real.sqrt (iidLaw P x) * Real.sqrt (iidLaw R x) := by
        rw [mul_assoc, ← sq, Real.sq_sqrt hp, mul_comm (Real.sqrt (iidLaw R x))] at hm
        exact hm
      have hz := mul_le_mul_of_nonneg_left hm' (Real.exp_pos A).le
      rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hz
    · positivity
  have hA : 0 ≤ 1 - squaredHellinger P R / 2 := by
    rw [← affinity_identity P R hP hR]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hf : 1 - squaredHellinger P R / 2 ≤ Real.exp (-9 * sigma^2 / 32) := by
    have hexp := Real.add_one_le_exp (-9 * sigma^2 / 32)
    nlinarith
  calc
    _ ≤ ∑ x : Fin k → Ω, Real.exp A * (Real.sqrt (iidLaw P x) * Real.sqrt (iidLaw R x)) :=
      Finset.sum_le_sum fun i _ => single i
    _ = Real.exp A * (1 - squaredHellinger P R / 2) ^ k := by
      rw [← Finset.mul_sum, affinity_iid P R hP hR k]
    _ ≤ Real.exp A * Real.exp (-9 * sigma^2 / 32) ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA hf _) (Real.exp_pos A).le
    _ = Real.exp (A + (k:ℝ) * (-9 * sigma^2 / 32)) := by
      rw [Real.exp_add, Real.exp_natCast_mul]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      dsimp [A]
      nlinarith [mul_nonneg (Nat.cast_nonneg k : 0 ≤ (k:ℝ)) (sq_pos_of_pos positive).le]

/-- Domination and separation of a finite rounded cover imply a uniform
likelihood tail, including for fits chosen after observing the sites. -/
theorem finite_rounded_likelihood_tail {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (P : Ω → ℝ) (hP : probabilityVector P) (fits : Set (Ω → ℝ))
    (validFits : ∀ Q ∈ fits, probabilityVector Q)
    (grid : Finset (Ω → ℝ)) (sigma : ℝ) (positive : 0 < sigma) (k : ℕ)
    (cover : ∀ Q ∈ fits, ∃ R ∈ grid,
      probabilityVector R ∧ (3 * sigma / 4) ^ 2 ≤ squaredHellinger P R ∧
      ∀ x, Real.exp (-sigma ^ 2 / 32) * Q x ≤ R x) :
    likelihoodTail P fits k (Real.exp (- (k : ℝ) * sigma ^ 2 / 16)) ≤
      (grid.card : ℝ) * Real.exp (- (k : ℝ) * sigma ^ 2 / 8) := by
  classical
  let good := grid.filter fun R => probabilityVector R ∧
    (3 * sigma / 4) ^ 2 ≤ squaredHellinger P R
  let cross (R : Ω → ℝ) (x : Fin k → Ω) :=
    if Real.exp (-(k:ℝ)*sigma^2*(3/32)) * iidLaw P x ≤ iidLaw R x then iidLaw P x else 0
  have hcross (R : Ω → ℝ) (x : Fin k → Ω) : 0 ≤ cross R x := by
    dsimp [cross]
    split
    · exact (iid_probability P hP k).1 x
    · exact le_rfl
  have implication (x : Fin k → Ω) (Q : Ω → ℝ) (hQ : Q ∈ fits)
      (hl : Real.exp (-(k:ℝ)*sigma^2/16) * iidLaw P x ≤ iidLaw Q x) :
      iidLaw P x ≤ ∑ R ∈ good, cross R x := by
    obtain ⟨R, hm, hR, hs, hd⟩ := cover Q hQ
    have hh : R ∈ good := Finset.mem_filter.mpr ⟨hm, hR, hs⟩
    have hdom : Real.exp ((k:ℝ)*(-sigma^2/32)) * iidLaw Q x ≤ iidLaw R x := by
      unfold iidLaw
      have hconst : (∏ _i : Fin k, Real.exp (-sigma^2/32)) = Real.exp (-sigma^2/32)^k := by simp
      rw [Real.exp_natCast_mul, ← hconst, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀
        (fun i _ => mul_nonneg (Real.exp_pos _).le ((validFits Q hQ).1 (x i)))
        (fun i _ => hd (x i))
    have hc := (mul_le_mul_of_nonneg_left hl (Real.exp_pos ((k:ℝ)*(-sigma^2/32))).le).trans hdom
    rw [← mul_assoc, ← Real.exp_add] at hc
    have hrewrite : (k:ℝ)*(-sigma^2/32) + (-(k:ℝ)*sigma^2/16) =
        -(k:ℝ)*sigma^2*(3/32) := by ring
    rw [hrewrite] at hc
    have hval : cross R x = iidLaw P x := ite_eq_left hc
    rw [← hval]
    exact Finset.single_le_sum (fun r _ => hcross r x) hh
  unfold likelihoodTail
  calc
    _ ≤ ∑ x : Fin k → Ω, ∑ R ∈ good, cross R x := by
      apply Finset.sum_le_sum
      intro x _
      split
      · rename_i hc
        obtain ⟨Q, hQ, hl⟩ := hc
        exact implication x Q hQ hl
      · exact Finset.sum_nonneg fun R _ => hcross R x
    _ = ∑ R ∈ good, ∑ x : Fin k → Ω, cross R x := Finset.sum_comm
    _ ≤ ∑ _R ∈ good, Real.exp (-(k:ℝ)*sigma^2/8) := by
      apply Finset.sum_le_sum
      intro R hr
      obtain ⟨_, hR, hs⟩ := Finset.mem_filter.mp hr
      exact single_likelihood_bound P R hP hR sigma positive k hs
    _ = (good.card : ℝ) * Real.exp (-(k:ℝ)*sigma^2/8) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))) (Real.exp_pos _).le

end RareStateSelection
