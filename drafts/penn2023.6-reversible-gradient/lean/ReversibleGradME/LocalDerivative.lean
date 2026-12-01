import ReversibleGradME.Defs

noncomputable section
open scoped BigOperators

namespace ReversibleGradME

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem scale_derivative (w : ℝ → I → ℝ) (h : I → ℝ) (t : ℝ)
    (hw : ∀ i, HasDerivAt (fun s => w s i) (h i) t) (i j : I) :
    HasDerivAt (fun s => scale (w s) i j) (dscale h i j) t := by
  by_cases hij : i = j
  · simp only [scale, dscale, if_pos hij]
    exact hasDerivAt_const t 1
  · have hh := (((hw i).fun_add (hw j)).div_const 2).const_sub (1 : ℝ)
    simpa only [scale, dscale, if_neg hij, neg_div] using hh

theorem fresh_derivative (w : ℝ → I → ℝ) (X : ℝ → Mat I)
    (h : I → ℝ) (H : Mat I) (t : ℝ)
    (hw : ∀ i, HasDerivAt (fun s => w s i) (h i) t)
    (hX : ∀ i j, HasDerivAt (fun s => X s i j) (H i j) t) (i : I) :
    HasDerivAt (fun s => fresh (w s) (X s) i)
      (dfresh (w t) (X t) h H i) t := by
  have hs : HasDerivAt (fun s => ∑ j, w s j * X s i j)
      (∑ j, (h j * X t i j + w t j * H i j)) t := by
    apply HasDerivAt.fun_sum
    intro j _
    exact (hw j).mul (hX i j)
  exact ((hw i).div_const 4).add (hs.div_const 2)

theorem stage_derivative (w : ℝ → I → ℝ) (X : ℝ → Mat I)
    (h : I → ℝ) (H : Mat I) (t : ℝ)
    (hw : ∀ i, HasDerivAt (fun s => w s i) (h i) t)
    (hX : ∀ i j, HasDerivAt (fun s => X s i j) (H i j) t) :
    ∀ a b, HasDerivAt (fun s => stage (w s) (X s) a b)
      (dstage (w t) (X t) h H a b) t := by
  intro a b
  cases a with
  | none =>
      cases b with
      | none => exact hasDerivAt_const t 0
      | some j => exact fresh_derivative w X h H t hw hX j
  | some i =>
      cases b with
      | none => exact fresh_derivative w X h H t hw hX i
      | some j => exact (scale_derivative w h t hw i j).mul (hX i j)

end ReversibleGradME
