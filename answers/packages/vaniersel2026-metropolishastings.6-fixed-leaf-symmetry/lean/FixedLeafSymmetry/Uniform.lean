module

public import FixedLeafSymmetry.Estimate

set_option autoImplicit false

@[expose] public section

namespace FixedLeafSymmetry
open Finset Relation FixedLeafSymmetry.Proof

noncomputable section

open scoped Classical

variable {n : ℕ}

variable {r : ℕ}

namespace Estimate

theorem zero_rank (n : ℕ) : total n 0 = simple n 0 ∧ moved n 0 = 0 := by
  constructor
  · have hs (x : Tier n 0) : x.rep.Simple := by
      by_contra hx
      obtain ⟨⟨t,u⟩, h⟩ := card_pos.mp (Net.doubles_pos hx)
      obtain ⟨_, he, _⟩ := Net.peel ((Net.mem_doubles _).mp h)
      rw [x.rep_rank] at he
      omega
    simp [simple_eq, total_eq, hs]
  have h := fold_bound n 0
  simpa using h

theorem bottom {L : ℝ} (hl : 64 ≤ L) (n : ℕ) : Control n L 0 := by
  have hn := weight_nonneg n 0
  obtain ⟨ht, hm⟩ := zero_rank n
  constructor
  · rw [history_step, ht]
    have h₀ : history n 0 = 0 := by simp [history]
    rw [h₀, mul_zero, add_zero]
    have e := simple_le n 0
    rw [hm, Nat.cast_zero] at e
    nlinarith
  · simp [history]
    exact mul_nonneg (by linarith) hn
  rw [hm, Nat.cast_zero, mul_zero]
  exact mul_nonneg (by linarith) hn

theorem Control.relax {c L : ℝ} (h : Control n c r) (hc : c ≤ L) : Control n L r := by
  have hm := mul_le_mul_of_nonneg_right hc (weight_nonneg n r)
  exact ⟨h.current.trans hm, h.delayed.trans hm, h.exceptional.trans hm⟩

theorem uniform {K : ℕ} (hk : 32 ≤ K) (hc : 64 * growthBase ^ 2 ≤ K) :
    ∃ L, 64 ≤ L ∧ ∀ n r, 0 < n → 2*K ≤ n+r → Control n L r := by
  choose B hB seed using fun i : Fin K =>
    start (n := i.val + 1) (r := K) (by omega) (by omega)
  let L := 64 + ∑ i, B i
  have hl : 64 ≤ L := le_add_of_nonneg_right (sum_nonneg fun i _ => by linarith [hB i])
  refine ⟨L, hl, ?_⟩
  intro n r hn hnr
  by_cases h : K ≤ n
  · suffices ∀ j, Control n L j from this r
    intro j
    induction j with
    | zero => exact bottom hl n
    | succ j ih => exact Control.next (by omega) (by omega) hl ih
  have h₁ : Control n L K := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    let i : Fin K := ⟨n, by omega⟩
    refine (seed i).relax ?_
    exact (single_le_sum (f := B) (fun j _ => by linarith [hB j]) (mem_univ i)).trans
      (le_add_of_nonneg_left (by norm_num))
  have hr : K ≤ r := by omega
  clear hnr
  induction r, hr using Nat.le_induction with
  | base => exact h₁
  | succ r hr ih => exact Control.next (by omega) (by omega) hl ih

theorem square (h : 8 ≤ n+r) :
    ((n : ℝ)+r+2)^2 * weight n r ≤ 4 * ((r : ℝ)+1) * weight n (r+1) := by
  have ht : (n : ℝ)+r+3 ≤ arcCount n r := by
    exact_mod_cast (show n+r+3 ≤ arcCount n r by unfold arcCount; omega)
  have hg := growth n r
  push_cast at hg
  exact le_trans (mul_le_mul_of_nonneg_right (by nlinarith : ((n : ℝ)+r+2)^2 ≤
    (arcCount n r : ℝ) * (arcCount n r - 1 : ℝ)) (weight_nonneg n r)) hg

theorem adjacent (h : 8 ≤ n+r) :
    ((n : ℝ)+r+2)^4 * weight n r ≤
    16 * ((r : ℝ)+2) * ((r : ℝ)+1) * weight n (r+2) := by
  have ha := square h
  have hb := square (n := n) (r := r+1) (by omega)
  push_cast at hb
  have hh : ((n : ℝ)+r+2)^2 ≤ ((n : ℝ)+(r+1)+2)^2 := by gcongr; linarith
  linarith only [mul_le_mul_of_nonneg_left ha
    (show 0 ≤ ((n : ℝ)+r+2)^2 by positivity),
    mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hh (weight_nonneg n (r+1))).trans hb)
        (show 0 ≤ 4 * ((r : ℝ)+1) by positivity)]

theorem estimate {L : ℝ} (h : 8 ≤ n+r) (hl : 64 ≤ L) (hc : Control n L r) :
    ((n : ℝ)+r+2)^3 * moved n (r+2) ≤
      (64 * (growthBase : ℝ)^2 * L) * ((r : ℝ)+2) * ((r : ℝ)+1) * weight n (r+2) := by
  have hs := weighted_fold n (r+1)
  push_cast at hs
  have hf : (moved n (r+2) : ℝ) ≤
      4 * ((n : ℝ)+r+2) * (growthBase : ℝ)^2 * (L * weight n r) := by
    exact hs.trans (mul_le_mul
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hc.current
      (history_nonneg n (r+1)) (by positivity))
  have hL : 0 ≤ L := by linarith
  linarith only [mul_le_mul_of_nonneg_left hf
    (show 0 ≤ ((n : ℝ)+r+2)^3 by positivity),
    mul_le_mul_of_nonneg_left (adjacent h)
    (show 0 ≤ 4 * (growthBase : ℝ)^2 * L by positivity)]

end Estimate

end
end FixedLeafSymmetry
