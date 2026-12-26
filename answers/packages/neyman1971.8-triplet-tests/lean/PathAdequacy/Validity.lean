module
public import PathAdequacy.Product
public import PathAdequacy.Fisher
import Mathlib.Tactic
@[expose] public noncomputable section
namespace PathAdequacy
open Finset
open scoped Classical

variable {n m : ℕ}

theorem tail_calibration (a b : ℕ → ℝ) (L U : ℕ)
    (hn : ∀ i ∈ Icc L U, 0 ≤ a i) (hb : ∀ i ∈ Icc L U, 0 < b i)
    (adj : boundedRatio a b L U) (α : ℝ) (ha : 0 ≤ α)
    (T : Finset ℕ) (sub : T ⊆ Icc L U)
    (bad : ∀ i ∈ T, (∑ j ∈ Icc L U, if i ≤ j then b j else 0) ≤ α * ∑ j ∈ Icc L U, b j) :
    (∑ i ∈ T, a i) ≤ α * ∑ i ∈ Icc L U, a i := by
  have na := sum_nonneg hn
  rcases T.eq_empty_or_nonempty with e|h
  · rw [e,sum_empty]
    exact mul_nonneg ha na
  let i := T.min' h
  have hi := T.min'_mem h
  let g := fun j : ℕ => if i ≤ j then (1:ℝ) else 0
  have gm : Monotone g := by
    intro j k e
    dsimp [g]
    split_ifs <;> first | norm_num; done | omega
  have cmp := compare_rows hb adj g gm
  have p := sum_pos hb (show (Icc L U).Nonempty from ⟨i,sub hi⟩)
  have le : (∑ j ∈ T, a j) ≤ ∑ j ∈ Icc L U, a j * g j := by
    have eq : (∑ j ∈ T, a j) = ∑ j ∈ T, a j * g j := by
      apply sum_congr rfl
      intro j hj
      simp [g,show i ≤ j from T.min'_le _ hj]
    rw [eq]
    apply sum_le_sum_of_subset_of_nonneg sub
    exact fun j hj _ => mul_nonneg (hn j hj) (ite_nonneg zero_le_one le_rfl)
  apply le_of_mul_le_mul_right _ p
  apply le_trans (mul_le_mul_of_nonneg_right le p.le)
  refine cmp.trans ?_
  rw [mul_comm α, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ na
  simpa only [g,mul_ite,mul_one,mul_zero] using bad i hi

theorem tilt_valid (S : Finset ℕ) (b : ℕ → ℝ) (s : ℝ) (e : S.Nonempty)
    (pos : ∀ k ∈ S, 0 < b k) (hs : 1 ≤ s) :
    (∀ k, 0 ≤ normTilt S b s k) ∧ Monotone (normTilt S b s) ∧
    (∑ k ∈ S, b k * normTilt S b s k) = ∑ k ∈ S, b k := by
  have p := sum_pos pos e
  have ps := zero_lt_one.trans_le hs
  have q := sum_pos (fun k hk => mul_pos (pos k hk) (pow_pos ps k)) e
  refine ⟨fun k => mul_nonneg (pow_nonneg ps.le k) (div_pos p q).le,?_,?_⟩
  · intro i j le
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hs le) (div_pos p q).le
  simp only [normTilt,← mul_assoc,← sum_mul]
  exact mul_div_cancel₀ _ q.ne'

theorem markov (X : Type) [Fintype X] (p F : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hf : ∀ x, 0 ≤ F x) (he : (∑ x, p x * F x) ≤ ∑ x, p x)
    (α : ℝ) (ha : 0 ≤ α) (lt : α < 1) (P : X → ℝ)
    (worst : ∀ x, min 1 (1 / F x) ≤ P x) (pos : ∀ x, 0 < F x) :
    (∑ x, if P x ≤ α then p x else 0) ≤ α * ∑ x, p x := by
  apply le_trans _ (mul_le_mul_of_nonneg_left he ha)
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  split
  next h =>
    have lem := (min_le_iff.mp ((worst x).trans h)).resolve_left lt.not_ge
    have fac := (div_le_iff₀ (pos x)).mp lem
    linarith only [mul_le_mul_of_nonneg_left fac (hp x)]
  exact mul_nonneg ha (mul_nonneg (hp x) (hf x))

end PathAdequacy
