module
public import EwensEntropy.Distribution
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic
public section
namespace EwensEntropy

/-- An inclusive-tail query only reaches the integer quotients of its starting threshold. -/
theorem quotient_budget (h : ℕ) : ∃ S : Finset ℕ, S.card ≤ 2*Nat.sqrt h+1 ∧
    ∀ factors : List ℕ, factors.foldl Nat.div h ∈ S := by
  let s := Nat.sqrt h
  let small := Finset.range (s+1)
  let large := (Finset.range s).image fun j => h/(j+1)
  refine ⟨small ∪ large, ?_, ?_⟩
  · calc
      (small ∪ large).card ≤ small.card + large.card := Finset.card_union_le _ _
      _ ≤ (s+1) + s := by
        apply Nat.add_le_add
        · simp [small]
        · exact (Finset.card_image_le.trans (by simp))
      _ = _ := by dsimp [s]; omega
  · intro factors
    have quotient (xs : List ℕ) (t : ℕ) : xs.foldl Nat.div t = t/xs.prod := by
      induction xs generalizing t with
      | nil => simp
      | cons j xs ih =>
        change xs.foldl Nat.div (t/j) = t/(j*xs.prod)
        rw [ih,Nat.div_div_eq_div_mul]
    rw [quotient]
    let d := factors.prod
    change h/d ∈ small ∪ large
    by_cases z : d = 0
    · simp [z,small]
    by_cases le : d ≤ s
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨d-1,Finset.mem_range.mpr (by omega),by rw [show d-1+1=d by omega]⟩)
    · apply Finset.mem_union_left
      apply Finset.mem_range.mpr
      apply (Nat.div_lt_iff_lt_mul (by omega : 0<d)).mpr
      exact (Nat.lt_succ_sqrt h).trans_le (Nat.mul_le_mul_left (s+1) (by omega))

end EwensEntropy
