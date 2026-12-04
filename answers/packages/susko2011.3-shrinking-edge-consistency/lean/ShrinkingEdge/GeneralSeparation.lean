import ShrinkingEdge.GeneralModel
import ShrinkingEdge.Separation

namespace ShrinkingEdge
open scoped BigOperators
noncomputable section

theorem bounded_product_difference {α : Type*} [DecidableEq α]
    (s : Finset α) (f g : α → ℝ) (ε : ℝ)
    (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i, |g i| ≤ 1)
    (hfg : ∀ i, |f i - g i| ≤ ε) :
    |(∏ i ∈ s, f i) - (∏ i ∈ s, g i)| ≤ (s.card : ℝ) * ε := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hb : |∏ j ∈ s, g j| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun j _ => abs_nonneg _) (fun j _ => hg j)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
      Nat.cast_add, Nat.cast_one]
    calc
      _ = |f i * ((∏ j ∈ s, f j) - (∏ j ∈ s, g j)) +
          (f i - g i) * (∏ j ∈ s, g j)| := by congr 1; ring
      _ ≤ |f i * ((∏ j ∈ s, f j) - (∏ j ∈ s, g j))| +
          |(f i - g i) * (∏ j ∈ s, g j)| := abs_add_le _ _
      _ = |f i| * |(∏ j ∈ s, f j) - (∏ j ∈ s, g j)| +
          |f i - g i| * |∏ j ∈ s, g j| := by rw [abs_mul, abs_mul]
      _ ≤ |(∏ j ∈ s, f j) - (∏ j ∈ s, g j)| + |f i - g i| := by
        nlinarith [mul_le_mul_of_nonneg_right (hf i)
          (abs_nonneg ((∏ j ∈ s, f j) - (∏ j ∈ s, g j))),
          mul_le_mul_of_nonneg_left hb (abs_nonneg (f i - g i))]
      _ ≤ ((s.card : ℝ) + 1) * ε := by linarith [hfg i]

theorem determinant_lipschitz (r : ℕ) (A B : StateMatrix r) (ε : ℝ)
    (hA : ∀ i j, |A i j| ≤ 1) (hB : ∀ i j, |B i j| ≤ 1)
    (hAB : ∀ i j, |A i j - B i j| ≤ ε) :
    |A.det - B.det| ≤ (r.factorial : ℝ) * r * ε := by
  classical
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin r),
        |Equiv.Perm.sign σ • (∏ i, A (σ i) i) -
          Equiv.Perm.sign σ • (∏ i, B (σ i) i)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ σ : Equiv.Perm (Fin r), |(∏ i, A (σ i) i) - (∏ i, B (σ i) i)| := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [← smul_sub]
      exact (AbsoluteValue.abs : AbsoluteValue ℝ ℝ).map_units_int_smul _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin r), (r : ℝ) * ε := by
      apply Finset.sum_le_sum
      intro σ _
      simpa using bounded_product_difference Finset.univ
        (fun i => A (σ i) i) (fun i => B (σ i) i) ε
        (fun i => hA _ _) (fun i => hB _ _) (fun i => hAB _ _)
    _ = (r.factorial : ℝ) * r * ε := by
      simp [Fintype.card_perm, nsmul_eq_mul, mul_assoc]

theorem pairJoint_bounds (r : ℕ) (p : Pattern r → ℝ) (hp : IsLaw p)
    (i j : Fin 4) (u v : Fin r) :
    0 ≤ pairJoint r p i j u v ∧ pairJoint r p i j u v ≤ 1 :=
  event_mass_bounds p hp (fun x => leaf x i = u ∧ leaf x j = v)

theorem detPair_bound (r : ℕ) (p : Pattern r → ℝ) (hp : IsLaw p) (i j : Fin 4) :
    |detPair r p i j| ≤ (r.factorial : ℝ) := by
  have hb := Matrix.det_le (abv := (AbsoluteValue.abs : AbsoluteValue ℝ ℝ))
    (A := pairJoint r p i j) (x := (1 : ℝ)) (fun u v => by
      change |pairJoint r p i j u v| ≤ 1
      rw [abs_of_nonneg (pairJoint_bounds r p hp i j u v).1]
      exact (pairJoint_bounds r p hp i j u v).2)
  simpa [detPair, nsmul_eq_mul] using hb

theorem detPair_lipschitz (r : ℕ) (p q : Pattern r → ℝ)
    (hp : IsLaw p) (hq : IsLaw q) (i j : Fin 4) :
    |detPair r p i j - detPair r q i j| ≤
      (r.factorial : ℝ) * r * l1 p q := by
  apply determinant_lipschitz
  · intro u v
    rw [abs_of_nonneg (pairJoint_bounds r p hp i j u v).1]
    exact (pairJoint_bounds r p hp i j u v).2
  · intro u v
    rw [abs_of_nonneg (pairJoint_bounds r q hq i j u v).1]
    exact (pairJoint_bounds r q hq i j u v).2
  · intro u v
    exact event_mass_lipschitz p q (fun x => leaf x i = u ∧ leaf x j = v)

theorem product_lipschitz_with_bound (a b c d B ε : ℝ)
    (hB : 0 ≤ B) (hb : |b| ≤ B) (hc : |c| ≤ B)
    (hac : |a - c| ≤ ε) (hbd : |b - d| ≤ ε) :
    |a * b - c * d| ≤ 2 * B * ε := by
  calc
    _ = |(a - c) * b + c * (b - d)| := by congr 1; ring
    _ ≤ |(a - c) * b| + |c * (b - d)| := abs_add_le _ _
    _ = |a - c| * |b| + |c| * |b - d| := by rw [abs_mul, abs_mul]
    _ ≤ |a - c| * B + B * |b - d| :=
      add_le_add (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hc (abs_nonneg _))
    _ ≤ 2 * B * ε := by
      nlinarith [mul_le_mul_of_nonneg_right hac hB,
        mul_le_mul_of_nonneg_left hbd hB]

theorem determinant_gap_lipschitz (r : ℕ) (p q : Pattern r → ℝ)
    (hp : IsLaw p) (hq : IsLaw q) :
    |detGap2 r p - detGap2 r q| ≤ 4 * r * (r.factorial : ℝ)^2 * l1 p q ∧
    |detGap3 r p - detGap3 r q| ≤ 4 * r * (r.factorial : ℝ)^2 * l1 p q := by
  have prodBound (i j k l : Fin 4) :
      |detPair r p i j * detPair r p k l - detPair r q i j * detPair r q k l| ≤
        2 * (r.factorial : ℝ) * ((r.factorial : ℝ) * r * l1 p q) :=
    product_lipschitz_with_bound _ _ _ _ _ _ (Nat.cast_nonneg _)
      (detPair_bound r p hp k l) (detPair_bound r q hq i j)
      (detPair_lipschitz r p q hp hq i j) (detPair_lipschitz r p q hp hq k l)
  have h01 := prodBound 0 1 2 3
  constructor
  · have h03 := prodBound 0 3 1 2
    calc
      _ = |(detPair r p 0 1 * detPair r p 2 3 - detPair r q 0 1 * detPair r q 2 3) -
          (detPair r p 0 3 * detPair r p 1 2 - detPair r q 0 3 * detPair r q 1 2)| := by
        unfold detGap2; congr 1; ring
      _ ≤ |detPair r p 0 1 * detPair r p 2 3 - detPair r q 0 1 * detPair r q 2 3| +
          |detPair r p 0 3 * detPair r p 1 2 - detPair r q 0 3 * detPair r q 1 2| := abs_sub _ _
      _ ≤ _ := by nlinarith
  · have h02 := prodBound 0 2 1 3
    calc
      _ = |(detPair r p 0 1 * detPair r p 2 3 - detPair r q 0 1 * detPair r q 2 3) -
          (detPair r p 0 2 * detPair r p 1 3 - detPair r q 0 2 * detPair r q 1 3)| := by
        unfold detGap3; congr 1; ring
      _ ≤ |detPair r p 0 1 * detPair r p 2 3 - detPair r q 0 1 * detPair r q 2 3| +
          |detPair r p 0 2 * detPair r p 1 3 - detPair r q 0 2 * detPair r q 1 3| := abs_sub _ _
      _ ≤ _ := by nlinarith

end
end ShrinkingEdge
