module
public import FairLCS.Match
import Mathlib.Tactic
@[expose] public noncomputable section
namespace FairLCS
open Finset
open scoped Classical

theorem steps (n : ℕ) (p : Pos n) (x : Cube (Pos n)) :
    grad (score n) p x = 0 ∨ grad (score n) p x = 1 ∨ grad (score n) p x = -1 := by
  have h := single n x p
  have k := single n (turn p x) p
  rw [turn_turn] at k
  have c : lcs x = lcs (turn p x) ∨ lcs x = lcs (turn p x) + 1 ∨
      lcs (turn p x) = lcs x + 1 := by omega
  unfold grad score
  rcases c with e | e | e <;> rcases sign_cases x p with a | a <;> simp [a,e]

theorem lipschitz (n : ℕ) : Regular (score n) := by
  intro p x
  have h := single n x p
  have k := single n (turn p x) p
  rw [turn_turn] at k
  unfold score
  have a : (lcs x : ℝ) ≤ lcs (turn p x) + 1 := by exact_mod_cast h
  have b : (lcs (turn p x) : ℝ) ≤ lcs x + 1 := by exact_mod_cast k
  rw [abs_le]
  constructor <;> linarith

theorem adjacent (n : ℕ) (b : Bool) (u v : Fin n)
    (adj : u.val+1 = v.val ∨ v.val+1 = u.val) :
    Local (score n) (b,u) (b,v) := by
  refine ⟨by simp; omega, ?_⟩
  intro x same
  have c : |grad (score n) (b,u) x - grad (score n) (b,v) x| ≤ 1 := by
    have eq : sgn x (b,v) = sgn x (b,u) := by simp [sgn,same]
    unfold grad
    rw [eq, ← mul_sub, abs_mul, sgn_abs, one_mul, abs_le]
    have a : score n (turn (b,u) x) ≤ score n (turn (b,v) x) + 1 := by
      unfold score
      exact_mod_cast swapCost n b u v adj same
    have d : score n (turn (b,v) x) ≤ score n (turn (b,u) x) + 1 := by
      unfold score
      exact_mod_cast swapCost n b v u adj.symm same.symm
    constructor <;> linarith
  rcases steps n (b,u) x with e | e | e <;>
    rcases steps n (b,v) x with d | d | d <;> norm_num [e,d] at ⊢ <;> norm_num [e,d] at c

theorem published (n : ℕ) : variance (score n) ≤ (n:ℝ)/4 := by
  have h := spectral (score n) (negative n)
  simp only [Pos, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Nat.cast_mul,
    Nat.cast_ofNat] at h
  have f := sum_nonneg (s := univ) (fun i _ => flat_pos (lipschitz n) i)
  have g := sum_nonneg (s := univ) (fun i _ => gap_pos (lipschitz n) i)
  linarith

theorem improved (n : ℕ) (big : 3 ≤ n) :
    variance (score n) ≤ 37 * n / 160 := by
  apply full (lipschitz n) big _ (negative n)
  rintro ⟨b,u⟩ ⟨c,v⟩ ⟨eq,near⟩
  change b = c at eq
  subst c
  exact adjacent n b u v near

end FairLCS
