module
public import MixtureRisk.Geometry
public import MixtureRisk.Bound
import Mathlib.Tactic
@[expose] public noncomputable section
namespace MixtureRisk
open Finset
open scoped Classical

variable {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]

theorem lift_law (p : I → ℝ) (e : I → Y) (hp : law p) : law (liftLaw p e) := by
  refine ⟨fun _ => sum_nonneg fun i _ => ite_nonneg (hp.1 i) le_rfl,?_⟩
  simpa [liftLaw,mean,hp.2] using project p e (fun _ => 1)

theorem lift_score (p : I → ℝ) (e : I → Y) (Q : Y → ℝ) :
    score (liftLaw p e) Q = score p (Q ∘ e) := by
  exact project p e (fun y => Real.log (Q y))

omit [Fintype Y] in
theorem lift_lower (p : I → ℝ) (e : I → Y) (inj : Function.Injective e)
    (P : Y → ℝ) (v : ℝ) (nn : ∀ y, 0 ≤ P y) (lo : ∀ i, v*p i ≤ P (e i)) :
    ∀ y, v*liftLaw p e y ≤ P y := by
  intro y
  by_cases hit : ∃ i, e i = y
  · obtain ⟨i,rfl⟩ := hit
    simpa [liftLaw,marginal,inj.eq_iff] using lo i
  · push Not at hit
    simpa [liftLaw,marginal,hit] using nn y

theorem cushion (g : ℝ) (hg : 0 < g) :
    ∃ s : ℝ, s ∈ Set.Ioo (0:ℝ) 1 ∧ 0 < g + 2*Real.log (1-s) := by
  refine ⟨1-Real.exp (-g/4),⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)),
    sub_lt_self _ (Real.exp_pos _)⟩,?_⟩
  rw [sub_sub_cancel,Real.log_exp]
  linarith

theorem positive_radius (g c : ℝ) (hg : 0 < g) :
    ∃ ε : ℝ, ε ∈ Set.Ioo (0:ℝ) 1 ∧ 0 < (1-ε)*g + ε*Real.log c := by
  let d := 2*(g+|Real.log c|+1)
  have hd : 0 < d := by unfold d; positivity
  have pos := div_pos hg hd
  refine ⟨g/d,⟨pos,(div_lt_one hd).mpr ?_⟩,?_⟩
  · unfold d
    linarith only [hg,abs_nonneg (Real.log c)]
  · have h := div_mul_cancel₀ g hd.ne'
    have bound := mul_le_mul_of_nonneg_left (neg_abs_le (Real.log c)) pos.le
    unfold d at *
    linarith only [h,bound,hg,pos]

end MixtureRisk
