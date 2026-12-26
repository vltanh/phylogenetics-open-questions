module
public import FragmentLaw.Long
@[expose] public noncomputable section
namespace FragmentLaw
open Finset Real Filter Topology
open scoped Classical Matrix

theorem total {I : Type} [Fintype I] (q : I → ℝ) (s : ℝ) : (∑ f, bits q s f) = 1 := by
  unfold bits
  rw [← Fintype.prod_sum (fun i (x : Bool × Bool) => coin (q i) x.1 * coin s x.2)]
  apply prod_eq_one
  intro i _
  simp [Fintype.sum_prod_type,coin]
  ring

theorem truncate {I : Type} [Fintype I] [DecidableEq I] (q : I → ℝ) (s : ℝ)
    (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (B : Finset I) (D : I → Finset I) (L : ℕ) (a : ℝ)
    (outside : ∀ i ∈ B, i ∉ D i) (size : ∀ i ∈ B, (D i).card = L)
    (same : ∀ i ∈ B, ∀ j ∈ D i, q j = a)
    (loss : (I → Bool × Bool) → ℝ)
    (prob : ∀ f, loss f ∈ Set.Icc (0:ℝ) 1)
    (support : ∀ f, loss f ≠ 0 → ∃ i ∈ B, long i (D i) f) :
    (∑ f, bits q s f * loss f) ≤ (∑ i ∈ B, q i) * s * (1-a)^L := by
  have coinPos (r : ℝ) (h : r ∈ Set.Icc (0:ℝ) 1) (x : Bool) : 0 ≤ coin r x := by
    cases x
    · exact sub_nonneg.mpr h.2
    exact h.1
  have w (f) : 0 ≤ bits q s f := prod_nonneg fun i _ =>
    mul_nonneg (coinPos _ (hq i) _) (coinPos _ hs _)
  let score := fun f i => if long i (D i) f then bits q s f else 0
  have pos (f i) : 0 ≤ score f i := by unfold score; split <;> simp [w]
  calc
    _ ≤ ∑ f, ∑ i ∈ B, score f i := by
      apply sum_le_sum
      intro f _
      by_cases e : loss f = 0
      · rw [e,mul_zero]
        exact sum_nonneg fun i _ => pos f i
      obtain ⟨i,b,h⟩ := support f e
      apply le_trans _ (single_le_sum (f := score f) (fun j _ => pos f j) b)
      unfold score
      rw [ite_eq_left h]
      exact mul_le_of_le_one_right (w f) (prob f).2
    _ = _ := by
      rw [sum_comm,sum_mul,sum_mul]
      apply sum_congr rfl
      intro i b
      rw [← size i b]
      exact exactCost q s i (D i) (outside i b) a (same i b)

end FragmentLaw
