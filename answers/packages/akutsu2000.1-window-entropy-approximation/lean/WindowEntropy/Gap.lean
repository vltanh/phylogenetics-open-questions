module
public import WindowEntropy.Encode

/-! Separation in average information content. -/
@[expose] public noncomputable section
namespace WindowEntropy
open Finset
variable {n m k d T r : ℕ} {P : Key n m k r → ℕ} {δ ε : ℝ}

theorem power_cap (G : Game n m k d) (good : GoodCode P T δ) (b : Budget n m k d r δ ε)
    (α : ℝ) (h : Sparse G α) (s : Row n r → ℕ) :
    totalPower G P T s ≤ (α+2*ε)*T*scale m d r := by
  apply (power_no good G α h s).trans
  linarith [mul_le_mul_of_nonneg_right b.2.1 (Nat.cast_nonneg (α:=ℝ) T),
    mul_le_mul_of_nonneg_right b.2.2 (Nat.cast_nonneg (α:=ℝ) T)]

theorem sparse_one (G : Game n m k d) : Sparse G 1 := by
  intro f g
  unfold satisfied
  have h : (1:ℝ) * m * d = ∑ _ : Fin m, (d:ℝ) := by simp
  rw [h]
  apply sum_le_sum
  intro v _
  rw [←G.regular v]
  exact sum_le_sum (fun i _ => by unfold vote; split_ifs <;> simp_all)

theorem entropy_gap (G : Game n m k d) (hr : 0<r) (good : GoodCode P T δ)
    (b : Budget n m k d r δ ε) :
    let I := encode G P T hr good.1
    (Perfect G → ∃ u, legal I u ∧ (1-ε)*T*scale m d r ≤ weight I * information I u) ∧
    (Sparse G ε → ∀ u, legal I u → weight I * information I u ≤ 6*ε*T*scale m d r) := by
  intro I
  constructor
  · intro h
    obtain ⟨s,ok,hs⟩ := power_yes good G h
    refine ⟨positions s,(legal_positions G P hr good.1 s).mpr ok,
      le_trans ?_ (hs.trans (power_information G P hr good.1 s ok).1)⟩
    linarith [mul_le_mul_of_nonneg_right b.1 (Nat.cast_nonneg (α:=ℝ) T)]
  intro h u hu
  let s (i : Row n r) := u (numRow i)
  have he : u = positions s := by funext i; simp [positions,s]
  rw [he] at hu ⊢
  have p := power_information G P hr good.1 s ((legal_positions G P hr good.1 s).mp hu)
  refine p.2.trans ?_
  have nn : 0 ≤ totalPower G P T s := sum_nonneg (fun _ _ => sq_nonneg _)
  have l : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [mul_le_mul_of_nonneg_right l nn,power_cap G good b ε h s]
end WindowEntropy
