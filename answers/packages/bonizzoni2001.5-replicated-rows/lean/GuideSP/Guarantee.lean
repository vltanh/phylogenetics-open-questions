module
public import GuideSP.Scripts
@[expose] public noncomputable section
namespace GuideSP
open Finset
open scoped Classical

variable {I A : Type} [Fintype I] {p : I → ℝ}

theorem direct (p : I → ℝ) (hp : Law p) (d E : I → I → ℝ) (γ out : ℝ)
    (spoke : ∀ i, out ≤ 2*avg p (d i))
    (both : ∀ i j, out + γ*d i j ≤ E i j) :
    out ≤ 2*pairs p d - pairs p (fun i j =>
      gain γ (d i j) (avg p (d i)) (avg p (d j)) (E i j)) := by
  have h (i j : I) : out + gain γ (d i j) (avg p (d i)) (avg p (d j)) (E i j) ≤
      avg p (d i) + avg p (d j) := by
    unfold gain
    rw [add_max]
    exact max_le (by linarith [spoke i,spoke j]) (by linarith [both i j])
  have a := pairs_le hp h
  simp only [pairs,add_avg,avg_const hp] at a
  unfold pairs
  linarith

theorem reliable (p : I → ℝ) (hp : Law p) (d Q E α : I → I → ℝ) (γ L out : ℝ)
    (spoke : ∀ i, out ≤ 2*avg p (d i))
    (both : ∀ i j, out + γ*d i j ≤ E i j)
    (lower : ∀ i j, d i j ≤ Q i j) (non : 0 ≤ L)
    (transferFee : ∀ i j, E i j ≤ avg p (Q i) + avg p (Q j) + α i j + L*(Q i j-d i j)) :
    out + pairs p (fun i j => stable γ (d i j) (α i j)) ≤
      2*pairs p Q + L*(pairs p Q - pairs p d) := by
  have up (i : I) := avg_mono hp (lower i)
  have h (i j : I) : out + stable γ (d i j) (α i j) ≤
      avg p (Q i) + avg p (Q j) + L*(Q i j-d i j) := by
    unfold stable
    rw [add_max]
    apply max_le
    · linarith [up i,up j,spoke i,spoke j,mul_nonneg non (sub_nonneg.mpr (lower i j))]
    linarith [both i j,transferFee i j]
  have a := pairs_le hp h
  simp only [pairs,add_avg,sub_avg,mul_avg,avg_const hp] at a
  unfold pairs
  linarith

theorem ratio (out W V H L : ℝ) (non : 0 ≤ L) (pos : 0 < W) (save : 0 ≤ H)
    (one : out ≤ 2*W) (two : out + H ≤ 2*V + L*(V-W)) :
    out ≤ (2 - 2*H/((2+L)*W + H))*V := by
  have a : 0 < (2+L)*W + H := by positivity
  apply le_of_mul_le_mul_left _ a
  rw [← mul_assoc,mul_sub,mul_div_cancel₀ _ a.ne']
  nlinarith [mul_le_mul_of_nonneg_right one (show 0 ≤ H+L*W by positivity),
    mul_le_mul_of_nonneg_left two pos.le]

theorem subTwo (W H L ρ : ℝ) (pos : 0 < W) (non : 0 ≤ L) (rate : 0 < ρ)
    (many : ρ * W ≤ H) :
    2 - 2*H/((2+L)*W + H) ≤ 2 - 2*ρ/(2+L+ρ) ∧ 2 - 2*ρ/(2+L+ρ) < 2 := by
  have h : 0 < H := lt_of_lt_of_le (by positivity) many
  constructor
  · apply sub_le_sub_left
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left many non]
  exact sub_lt_self 2 (by positivity)

end GuideSP
