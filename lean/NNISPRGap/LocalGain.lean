module

public import NNISPRGap.Optimizer
public import NNISPRGap.Balance
public import NNISPRGap.Transfer

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

/-- **Lemma 7** (`lem:gain`). Gain in profile likelihood on the frequency event for a certified move. -/
theorem edit_profile {E X R : Type} [Fintype E] [Fintype X] [Fintype R] {D : Classes X R}
    {n N : ℕ} (q : Scale n) (hm : Fintype.card E ≤ 2*n) (hr : Fintype.card R ≤ 2*n)
    (hN : 0 < N) {d : Fin N → X} (hd : good D q d)
    {f g : Report E X} (hf : regular n D f) (hg : regular n D g) (he : edit D q f g) :
    Real.exp (2*gap q N) * peak f d ≤ peak g d := by
  obtain ⟨a,ha,hT,hfloor⟩ := floored_peak q hr hm hN hd hf
  obtain ⟨C,hC⟩ := he
  obtain ⟨b,hb⟩ := hC a ha hT
  have hsite (x : X) := (site_law ha.1 f).1 x
  have hp : 0 ≤ likelihood f d a := Finset.prod_nonneg fun _ _ => hsite _
  have hcomp : Real.exp (∑ j, charge C q (d j)) * likelihood f d a ≤ likelihood g d b := by
    rw [Real.exp_sum, likelihood, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀
      (fun _ _ => mul_nonneg (Real.exp_pos _).le (hsite _))
      (fun _ _ => charge_site q hm hf hg ha hb _)
  refine le_trans ?_ ((profile_max g d).2 _ hb.1.1)
  calc
    _ = Real.exp (2*gap q N + 4*(N:ℝ)*q.s) *
        (Real.exp (-4*(N:ℝ)*q.s) * peak f d) := by
          rw [← mul_assoc, ← Real.exp_add, show 2 * gap q N + 4 * (N:ℝ) * q.s +
            -4 * N * q.s = 2 * gap q N by ring]
    _ ≤ Real.exp (2*gap q N + 4*(N:ℝ)*q.s) * likelihood f d a :=
      mul_le_mul_of_nonneg_left hfloor (Real.exp_pos _).le
    _ ≤ _ := le_trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (charge_sum q hr hd C)) hp) hcomp


end NNISPRGap
