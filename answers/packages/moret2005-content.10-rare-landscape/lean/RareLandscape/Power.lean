module

public import RareLandscape.Jump

@[expose] public noncomputable section

open RareLandscape Finset Filter
open scoped Topology

namespace RareLandscapeProof


variable {S X V : Type*} [Fintype S] [DecidableEq V] [DecidableEq S]
variable (P : Truth S X V) (F : Fit S P.pi)
include P F

lemma power_below (g h : S) (n : ℕ) (hn : n < JumpDistance F.Q g h) :
    (F.Q ^ n) g h = 0 := by
  induction n generalizing g with
  | zero =>
    have hh : g ≠ h := fun e => by subst h; simp [jump_zero] at hn
    simp [hh]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    refine sum_eq_zero fun i _ => ?_
    by_cases hq : F.Q g i = 0
    · rw [hq, zero_mul]
    have hg : JumpDistance F.Q g i ≤ 1 := by
      by_cases he : g = i
      · subst i; rw [jump_zero]; omega
      exact Nat.sInf_le (JumpWalk.cons he (lt_of_le_of_ne (F.rate.1 g i he) (Ne.symm hq))
        (JumpWalk.nil i))
    have tr := jump_triangle P F g i h
    rw [ih i (by omega), mul_zero]

lemma power_positive (g h : S) (n : ℕ) (hn : n = JumpDistance F.Q g h) :
    0 < (F.Q ^ n) g h := by
  induction n generalizing g with
  | zero =>
    have ge := (jump_metric P F).2.1 g h
    have hh := ge.mp (by simp [← hn])
    simp [hh]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    refine sum_pos' ?_ ?_
    · intro i _
      by_cases hq : F.Q g i = 0
      · rw [hq, zero_mul]
      by_cases hi : i = g
      · subst i
        rw [power_below P F g h n (by omega), mul_zero]
      have hq' := F.rate.1 g i (Ne.symm hi)
      have hg : JumpDistance F.Q g i ≤ 1 := Nat.sInf_le
        (JumpWalk.cons (Ne.symm hi) (lt_of_le_of_ne hq' (Ne.symm hq)) (JumpWalk.nil i))
      have tr := jump_triangle P F g i h
      obtain hh | hh := (show n ≤ JumpDistance F.Q i h by omega).eq_or_lt
      · exact mul_nonneg hq' (ih i hh).le
      rw [power_below P F i h n hh, mul_zero]
    · have u := jump_shortest P F g h
      rw [← hn] at u
      cases u with
      | @cons g i h n _ hp hw =>
        exact ⟨i, mem_univ i, mul_pos hp (ih i (le_antisymm
          (by
            have hg : JumpDistance F.Q g i ≤ 1 := Nat.sInf_le
              (JumpWalk.cons ‹g ≠ i› hp (JumpWalk.nil i))
            have tr := jump_triangle P F g i h
            omega)
          (Nat.sInf_le hw)))⟩

lemma coeff_pos (g h : S) : 0 < JumpCoefficient F.Q g h :=
  div_pos (power_positive P F g h _ rfl) (by positivity)

end RareLandscapeProof
