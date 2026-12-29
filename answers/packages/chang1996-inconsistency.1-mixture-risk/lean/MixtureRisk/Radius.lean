module
public import MixtureRisk.Push
public import MixtureRisk.Robust
public import MixtureRisk.Margin
import Mathlib.Tactic
@[expose] public noncomputable section
namespace MixtureRisk
open Finset
open scoped Classical

variable {X I : Type} [Fintype X] [Nonempty X] [Fintype I]

theorem neighborhood (X : Type) [Fintype X] [Nonempty X] (size : 1 < q X)
    (w t u : I → ℝ) (hw : law w)
    (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1) (hu : ∀ i, u i ∈ Set.Icc (0:ℝ) 1)
    (hm : mean w t ∈ Set.Ioo (0:ℝ) 1) (hn : mean w u ∈ Set.Ioo (0:ℝ) 1)
    (dep : 0 < cov w t u) :
    ∃ δ s ε : ℝ, δ ∈ Set.Ioo (0:ℝ) 1 ∧ s ∈ Set.Ioo (0:ℝ) 1 ∧ ε ∈ Set.Ioo (0:ℝ) 1 ∧
      ∀ P : X × X × X × X → ℝ, law P →
      (∀ y, (1-ε)*liftLaw (star w t u) diag y ≤ P y) →
      ∀ Q, (∀ y, Q y ∈ Set.Ioc (0:ℝ) 1) → otherFit Q →
        score P Q < score P (smooth (mean w t) (mean w u) δ s) := by
  let p := star (X := X) w t u
  let m := mean w t
  let n := mean w u
  have hp := star_law X w t u hw ht hu
  obtain ⟨δ,hd,pos,win⟩ := candidate X size w t u hw ht hu m n hm hn rfl rfl dep
  let diff := score p (wrong m n δ) - score p (model m n)
  obtain ⟨s,hs,gain⟩ := cushion diff (sub_pos.mpr win)
  let g := diff + 2*Real.log (1-s)
  obtain ⟨c,hc,minc⟩ := minimum X m n δ s hm hn hd hs
  obtain ⟨ε,he,cost⟩ := positive_radius g c gain
  refine ⟨δ,s,ε,hd,hs,he,?_⟩
  intro P hP lower Q bound fit
  apply transport _ _ _ _ ε g c (lift_law p diag hp) hP lower he.2.le hc minc bound _ cost
  rw [lift_score,lift_score]
  have le := competitor w t u hw ht hu hm hn Q (fun x => (bound x).1) fit
  have sm := retain p hp m n δ s hm hn hd hs pos
  change score p (Q ∘ diag) ≤ score p (model m n) at le
  unfold g diff
  linarith only [le,sm]

end MixtureRisk
