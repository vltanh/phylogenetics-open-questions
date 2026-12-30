module

public import Bicomb.Offspring
import all GroupElimination.Finite

@[expose] public noncomputable section
namespace Bicomb.ChildRule
open GroupElimination

variable {W : Weights} {v w : ℕ → ℕ → ℝ} {N : ℕ}

private theorem split_antitone (W : Weights) {a : ℕ} (ha : 0 < a) :
    Antitone (fun j => split W a (j+1)) := by
  apply antitone_nat_of_succ_le
  intro j
  unfold split weight
  simp only [Nat.add_sub_cancel]
  refine div_le_div₀ (W.nonneg _ _) (q_right_le W (a-1) j) (scale_pos _ _) ?_
  rw [show a+(j+1+1)-2 = (a+(j+1)-2)+1 by omega,scale]
  exact le_add_of_nonneg_right (W.nonneg _ _)

theorem edge_bound (W : Weights) (k : ℕ) : split W 1 (k+3) ≤ 1/4 := by
  refine (split_antitone W (a := 1) (by decide)
    (show 2 ≤ k+2 by omega)).trans ?_
  change split W 1 3 ≤ _
  rw [split,div_le_iff₀ (scale_pos W _)]
  norm_num [weight,scale_4,entry_0_2]
  linarith [(moment_bounds W).1]

theorem next_bound (W : Weights) (k : ℕ) : split W 2 (k+3) ≤ 1/5 := by
  refine (split_antitone W (a := 2) (by decide)
    (show 1 ≤ k+2 by omega)).trans ?_
  change split W 2 2 ≤ _
  rw [split,div_le_iff₀ (scale_pos W _)]
  norm_num [weight,scale_4]
  linarith [(moment_bounds W).2]

def pairMass (W : Weights) (v : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  v (i+2) j * clade W 2 i + v i (j+2) * clade W 2 j + v 2 (i+j) * split W i j

def Agree (v w : ℕ → ℕ → ℝ) (s : ℕ) : Prop :=
  ∀ i j, 0 < i → 0 < j → i+j = s → v i j = w i j

theorem difference (hv : ChildRule W v N) (hw : ChildRule W w N)
    {s : ℕ} (he : Agree v w s) (hn : s < N)
    (i j : ℕ) (hi : 0 < i) (hj : 0 < j) (hij : i+j = s) :
    (v (i+1) j - w (i+1) j) + (v i (j+1) - w i (j+1)) +
      (v 1 s - w 1 s) * split W i j = 0 := by
  have a := hv.down i j hi hj (by omega)
  have b := hw.down i j hi hj (by omega)
  rw [hij, he i j hi hj hij] at a
  rw [hij] at b
  linarith

/-- The errors on the first two survivor splits have opposite signs
if the edge entries differ and the preceding rows agree. -/
theorem opposite (hv : ChildRule W v N) (hw : ChildRule W w N) (k : ℕ)
    (hn : k+6 ≤ N) (he : Agree v w (k+5)) (hd : w 1 (k+5) < v 1 (k+5)) :
    pairMass W w 1 (k+3) < pairMass W v 1 (k+3) ∧
    pairMass W v 2 (k+2) < pairMass W w 2 (k+2) := by
  let d := v 1 (k+5) - w 1 (k+5)
  have hp : 0 < d := sub_pos.mpr hd
  have a := difference hv hw he (by omega) 1 (k+4) (by decide) (by omega) (by omega)
  have b := difference hv hw he (by omega) 2 (k+3) (by decide) (by omega) (by omega)
  have c := difference hv hw he (by omega) 3 (k+2) (by decide) (by omega) (by omega)
  change v 2 (k+4) - w 2 (k+4) + d + d * _ = 0 at a
  change v 3 (k+3) - w 3 (k+3) + (v 2 (k+4)-w 2 (k+4)) + d * _ = 0 at b
  change v 4 (k+2) - w 4 (k+2) + (v 3 (k+3)-w 3 (k+3)) + d * _ = 0 at c
  have h₂ : v 2 (k+4) - w 2 (k+4) ≤ -d :=
    by linarith [mul_nonneg hp.le (split_nonneg W 1 (k+4))]
  have h₃ : 0 < v 3 (k+3) - w 3 (k+3) :=
    by linarith [mul_le_mul_of_nonneg_left (next_bound W k) hp.le]
  have h₄ : v 4 (k+2) - w 4 (k+2) < 0 :=
    by linarith [mul_nonneg hp.le (split_nonneg W 3 (k+2))]
  have neg := h₂.trans_lt (neg_neg_of_pos hp)
  unfold pairMass
  rw [show 1+(k+3) = k+4 by omega, show 2+(k+2) = k+4 by omega,
    clade_2_1]
  constructor
  · have h₁ := mul_le_mul_of_nonpos_left (edge_bound W k) neg.le
    have h₅ := mul_pos hp (clade_pos W 2 (k+3))
    have h₆ := mul_le_mul_of_nonneg_left (next_bound W k) hp.le
    change w 3 (k+3) * (1/3) + w 1 (k+5) * _ + w 2 (k+4) * _ <
      v 3 (k+3) * (1/3) + v 1 (k+5) * _ + v 2 (k+4) * _
    dsimp [d] at *
    linarith
  · have a₁ := mul_neg_of_neg_of_pos h₄ (clade_pos W 2 2)
    have a₂ := mul_neg_of_neg_of_pos neg (clade_pos W 2 (k+2))
    have a₃ := mul_nonpos_of_nonpos_of_nonneg neg.le (split_nonneg W 2 (k+2))
    change v 4 (k+2) * _ + v 2 (k+4) * _ + v 2 (k+4) * _ <
      w 4 (k+2) * _ + w 2 (k+4) * _ + w 2 (k+4) * _
    linarith

end Bicomb.ChildRule
