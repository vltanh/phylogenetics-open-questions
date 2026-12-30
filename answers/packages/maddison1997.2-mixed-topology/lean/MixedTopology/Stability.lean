module

public import MixedTopology.Pulse

@[expose] public noncomputable section

namespace MixedTopology.Proof
open Finset

variable {I : Type*} [Fintype I] (n : ℕ) (M : I → I → ℝ)

theorem pulse_gap (hn : 3 ≤ n) (hm : Rows n M) (h : ℝ) (a : 0 ≤ h) (b : h < 1)
    (x y : I → ℝ) (i : I) (hi : ∀ j, |x j-y j| ≤ |x i-y i|) :
    (stay n h - h*outside n)*|x i-y i| ≤ |pulse n M h x i - pulse n M h y i| := by
  have hp := (mul_nonneg a (count_ineq n hn).1).trans (dominance n h hn a b).le
  have e := off_bound n M hm (x-y) i hi
  simp only [Pi.sub_apply,mul_sub,sum_sub_distrib] at e
  have f := mul_le_mul_of_nonneg_left e a
  have hd : |stay n h*(x i-y i)| ≤ |pulse n M h x i - pulse n M h y i| +
      |h * ((∑ j, M i j*x j) - ∑ j, M i j*y j)| := by
    convert abs_sub (pulse n M h x i - pulse n M h y i)
      (h * ((∑ j, M i j*x j) - ∑ j, M i j*y j)) using 2
    unfold pulse
    ring
  rw [abs_mul,abs_of_nonneg hp,abs_mul,abs_of_nonneg a] at hd
  linarith

theorem panel_gap (hn : 3 ≤ n) (hm : Rows n M) (h : ℝ) (a : 0 ≤ h) (b : h < 1)
    (x y : I → ℝ) (t : ℕ) (ε : ℝ)
    (he : ∀ j, |panel n M h x t j - panel n M h y t j| ≤ ε) (i : I) :
    (stay n h - h*outside n)^t * |x i-y i| ≤ ε := by
  have hp := sub_pos.mpr (dominance n h hn a b)
  induction t generalizing ε with
  | zero => simpa only [pow_zero,one_mul,panel] using he i
  | succ t ih =>
    obtain ⟨j,_,hj⟩ := exists_max_image univ
      (fun m => |panel n M h x t m-panel n M h y t m|) ⟨i,mem_univ _⟩
    have h₁ := ih _ (fun m => hj m (mem_univ m))
    have h₂ := pulse_gap n M hn hm h a b (panel n M h x t) (panel n M h y t)
      j (fun m => hj m (mem_univ m))
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left h₁ hp.le).trans (h₂.trans (he j))

end MixedTopology.Proof
