module

public import InversionMoments.ProcessDefs
public import InversionMoments.Interval

open scoped Classical

@[expose] public section

namespace InversionMoments

open Finset


private theorem shift_offset {s j n : ℕ} (hs : s < n) (hj : j < n) :
    offset n ((s+j)%n) s = j := by
  unfold offset
  by_cases q : s + j < n
  · rw [Nat.mod_eq_of_lt q,show s+j+n-s = j+n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hj]
  rw [Nat.mod_eq_sub_mod (by omega : n ≤ s+j),Nat.mod_eq_of_lt (by omega : s+j-n < n),
    show s+j-n+n-s = j by omega,Nat.mod_eq_of_lt hj]

theorem undo_offset {s n p : ℕ} (hs : s < n) (hp : p < n) :
    (s + offset n p s) % n = p := by
  unfold offset
  rw [Nat.add_mod_mod,show s + (p+n-s)=p+n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hp]

private theorem inside_action {n s l : ℕ} (p : Fin n)
    (h : offset n p s < l) :
    action s l p = ⟨(s + (l-1-offset n p s))%n, Nat.mod_lt _ (Nat.zero_le _ |>.trans_lt p.isLt)⟩ := by
  ext
  simp [action,invertPosition,h,show s + l - 1 - offset n p s = s + (l-1-offset n p s) by omega]

private theorem twice {n s l : ℕ} (hs : s < n) (hl : l ≤ n) (p : Fin n) (b : Bool) :
    action s l (action s l p) = p ∧
    invertSign n (action s l p) s l (invertSign n p s l b) = b := by
  by_cases k : offset n p s < l
  · have e : offset n (action s l p) s = l-1-offset n p s := by
      rw [inside_action p k]
      exact shift_offset hs (by omega)
    have k' : offset n (action s l p) s < l := by omega
    constructor
    · rw [inside_action _ k']
      apply Fin.ext
      simp only
      rw [e,show l-1-(l-1-offset n p s) = offset n p s by omega]
      exact undo_offset hs p.isLt
    simp [invertSign,k,k']
  have e : action s l p = p := by ext; simp [action,invertPosition,k]
  simp [e,invertSign,k]

theorem inversion_involutive (n s l : ℕ) (hs : s < n) (hl : l ≤ n) (X : Order n) :
    invert s l (invert s l X) = X := by
  funext i
  exact Prod.ext (twice hs hl (X i).1 (X i).2).1 (twice hs hl (X i).1 (X i).2).2

theorem order_preserved (n s l : ℕ) (hs : s < n) (hl : l ≤ n) (X : Order n) (hX : isOrder X) :
    isOrder (invert s l X) := by
  have h : Function.Involutive (action (n := n) s l) := fun p => (twice hs hl p false).1
  exact h.bijective.comp hX

theorem moment_self (n k : ℕ) (hn : 0 < n) (X : Order n) :
    moment k X X = 1 := by
  have m (g : Fin n) : star (coordinate k X g) * coordinate k X g = 1 := by
    have c : ‖coordinate k X g‖ = 1 := by
      unfold coordinate factor
      split <;> simp only [phase,norm_neg,Complex.norm_exp_ofReal_mul_I]
    rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,c]
    simp
  rw [moment]
  have u : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [m,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,div_self u]

end InversionMoments
