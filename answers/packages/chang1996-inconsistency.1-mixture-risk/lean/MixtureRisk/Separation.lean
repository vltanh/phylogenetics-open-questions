module
public import MixtureRisk.Geometry
public import MixtureRisk.Star
public import MixtureRisk.Bound
public import MixtureRisk.Gain
public import MixtureRisk.Contrast
import Mathlib.Tactic
@[expose] public noncomputable section
namespace MixtureRisk
open Finset
open scoped Classical

variable {X I : Type} [Fintype X] [Nonempty X] [Fintype I]

theorem competitor (w t u : I → ℝ) (hw : law w)
    (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1) (hu : ∀ i, u i ∈ Set.Icc (0:ℝ) 1)
    (hm : mean w t ∈ Set.Ioo (0:ℝ) 1) (hn : mean w u ∈ Set.Ioo (0:ℝ) 1)
    (Q : X × X × X × X → ℝ) (pos : ∀ x, 0 < Q x) (sep : otherFit Q) :
    score (star w t u) (Q ∘ diag) ≤ score (star (X := X) w t u) (model (mean w t) (mean w u)) := by
  have hq := alphabet_pos X
  obtain ⟨left,right⟩ := star_marginals X w t u hw ht hu
  unfold otherFit at sep
  have hit := split_bound _ _ _ _ _ (star_law X w t u hw ht hu)
    hq (fun i => pos (diag i)) (by
      rw [left]
      exact fun x => div_pos (row_pos _ ⟨hm.1.le, hm.2⟩ _ _) hq) (by
      rw [right]
      exact fun x => div_pos (row_pos _ ⟨hn.1.le, hn.2⟩ _ _) hq) sep
  rw [left,right] at hit
  refine hit.trans (le_of_eq ?_)
  apply congrArg (score _)
  funext x
  simp only [joint,model,base]
  field_simp

theorem candidate (X : Type) [Fintype X] [Nonempty X] (size : 1 < q X)
    (w t u : I → ℝ) (hw : law w)
    (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1) (hu : ∀ i, u i ∈ Set.Icc (0:ℝ) 1)
    (m n : ℝ) (hm : m ∈ Set.Ioo (0:ℝ) 1) (hn : n ∈ Set.Ioo (0:ℝ) 1)
    (mt : mean w t = m) (mu : mean w u = n) (dep : 0 < cov w t u) :
    ∃ δ : ℝ, δ ∈ Set.Ioo (0:ℝ) 1 ∧
      (∀ x : X × X × X, 0 < wrong m n δ x) ∧
      score (star (X := X) w t u) (model m n) < score (star (X := X) w t u) (wrong m n δ) := by
  have hq := alphabet_pos X
  have bc (a b d : X) : 0 < base m n a b d :=
    mul_pos (row_pos _ ⟨hm.1.le,hm.2⟩ _ _) (row_pos _ ⟨hn.1.le,hn.2⟩ _ _)
  have pp (x : X × X × X) : 0 < model m n x := div_pos (bc _ _ _) hq
  have bd (x : X × X × X) : -1 ≤ excess m n x := by
    unfold excess
    have nn : 0 ≤ switched m n x.2.1 x.2.2 :=
      div_nonneg (sum_nonneg fun _ _ => (bc _ _ _).le) hq.le
    linarith only [div_nonneg nn (bc x.1 x.2.1 x.2.2).le]
  have good : 0 < mean (star (X := X) w t u) (excess m n) := by
    rw [expected_excess X w t u hw ht hu m n hm hn mt mu]
    exact mul_pos (div_pos (sub_pos.mpr size) hq)
      (mul_pos (mul_pos (factor_pos X m hm) (factor_pos X n hn)) dep)
  obtain ⟨δ,hδ,cap,best⟩ := improve _ _ _ (star_law X w t u hw ht hu) pp bd good
  have eq : (fun x : X × X × X => model m n x * (1+δ*excess m n x)) = wrong m n δ := by
    funext x
    have pos := bc x.1 x.2.1 x.2.2
    unfold wrong model excess
    field_simp
    ring
  refine ⟨δ,⟨hδ,by linarith⟩,?_,eq ▸ best⟩
  intro x
  rw [← eq]
  apply mul_pos (pp x)
  linarith only [mul_le_mul_of_nonneg_left (bd x) hδ.le,cap]

end MixtureRisk
