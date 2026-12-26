import RandomRates.Bounds

namespace RandomRates

open scoped BigOperators

/-- The radius uses the minimum true correlation, not the unknown individual q. -/
theorem log_stability {rho eps q observed : ℝ} (hrho : 0 < rho)
    (heps : 0 ≤ eps) (hq : rho ≤ q)
    (herr : |observed - q| ≤ rho * (1 - Real.exp (-eps))) :
    0 < observed ∧ |Real.log observed - Real.log q| ≤ eps := by
  have hq0 : 0 < q := hrho.trans_le hq
  have hem := Real.exp_pos (-eps)
  have hep := Real.exp_pos eps
  have hem1 : Real.exp (-eps) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hscale := mul_le_mul_of_nonneg_right hq
    (by linarith : 0 ≤ 1 - Real.exp (-eps))
  have habs := abs_le.mp herr
  have hlo : q * Real.exp (-eps) ≤ observed := by nlinarith
  have hexp : 2 ≤ Real.exp eps + Real.exp (-eps) := by
    linarith [Real.add_one_le_exp eps, Real.add_one_le_exp (-eps)]
  have hplus := mul_le_mul_of_nonneg_left hexp hq0.le
  have hhi : observed ≤ q * Real.exp eps := by nlinarith
  have hobs : 0 < observed := (mul_pos hq0 hem).trans_le hlo
  have hloglo := Real.log_le_log (mul_pos hq0 hem) hlo
  have hloghi := Real.log_le_log hobs hhi
  rw [Real.log_mul hq0.ne' hem.ne', Real.log_exp] at hloglo
  rw [Real.log_mul hq0.ne' hep.ne', Real.log_exp] at hloghi
  refine ⟨hobs, abs_le.mpr ⟨?_, ?_⟩⟩ <;> linarith

theorem four_point_stability {a b c d A B C D gap eps : ℝ}
    (hgap : a + b + gap ≤ c + d) (heps : 4 * eps < gap)
    (hA : |A - a| ≤ eps) (hB : |B - b| ≤ eps)
    (hC : |C - c| ≤ eps) (hD : |D - d| ≤ eps) :
    A + B < C + D := by
  rcases abs_le.mp hA with ⟨hA1, hA2⟩
  rcases abs_le.mp hB with ⟨hB1, hB2⟩
  rcases abs_le.mp hC with ⟨hC1, hC2⟩
  rcases abs_le.mp hD with ⟨hD1, hD2⟩
  linarith

theorem finiteProb_mono {Ω : Type*} [Fintype Ω] (p : Ω → ℝ)
    (hp : ∀ x, 0 ≤ p x) {A B : Ω → Prop} (h : ∀ x, A x → B x) :
    finiteProb p A ≤ finiteProb p B := by
  classical
  unfold finiteProb
  apply Finset.sum_le_sum
  intro x _
  by_cases ha : A x
  · simp [ha, h x ha]
  · by_cases hb : B x
    · simp [ha, hb, hp x]
    · simp [ha, hb]

theorem finite_union_bound {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (A : ι → Ω → Prop) :
    finiteProb p (fun x => ∃ i, A i x) ≤ ∑ i, finiteProb p (A i) := by
  classical
  unfold finiteProb
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : ∃ i, A i x
  · rcases hx with ⟨i, hi⟩
    have hh := Finset.single_le_sum
      (s := (Finset.univ : Finset ι)) (a := i)
      (f := fun j => if A j x then p x else 0)
      (fun j _ => by split_ifs <;> first | exact hp x | positivity)
      (Finset.mem_univ i)
    rw [ite_eq_left (show ∃ j, A j x from ⟨i, hi⟩)]
    simpa [hi] using hh
  · simp only [hx, ite_false]
    exact Finset.sum_nonneg (fun j _ => by split_ifs <;> first | exact hp x | positivity)

/-- Generic probability transfer from coordinate bounds. Concentration.lean
derives the weighted Hoeffding instance from independent bounded locus variables. -/
theorem failure_from_coordinate_tails {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (bad : Ω → Prop) (A : ι → Ω → Prop)
    {B : ℝ} (hcover : ∀ x, bad x → ∃ i, A i x)
    (htails : ∀ i, finiteProb p (A i) ≤ B) :
    finiteProb p bad ≤ (Fintype.card ι : ℝ) * B := by
  calc
    finiteProb p bad ≤ finiteProb p (fun x => ∃ i, A i x) := finiteProb_mono p hp hcover
    _ ≤ ∑ i, finiteProb p (A i) := finite_union_bound p hp A
    _ ≤ ∑ _i : ι, B := Finset.sum_le_sum (fun i _ => htails i)
    _ = _ := by simp

end RandomRates
