module

public import FiveCycleImages

@[expose] public section

namespace FiveCycleImagesChallenge

open FiveCycleImages

theorem pendant_B_image (o : Obs9) :
    (∀ p : Params, domain04 p → member04 false (output04 false p)) ∧
    (member04 false o ↔ ∃! p : Params, domain04 p ∧ output04 false p = o) := by
  exact FiveCycleImages.pendant_B_image o

theorem hybrid_arc_image (o : Obs9) :
    (∀ p : Params, domain04 p → member04 true (output04 true p)) ∧
    (member04 true o ↔ ∃! p : Params, domain04 p ∧ output04 true p = o) := by
  exact FiveCycleImages.hybrid_arc_image o

theorem next_arc_image (o : Obs9) :
    (∀ p : Params, domain5 p → member5 (output5 p)) ∧
    (member5 o ↔ ∃! p : Params, domain5 p ∧ output5 p = o) := by
  exact FiveCycleImages.next_arc_image o

theorem pendant_C_image (o : Obs8) :
    (∀ p : Params, domain1 p → member1 (output1 p)) ∧
    (member1 o ↔ ∃! p : Params, domain1 p ∧ output1 p = o) := by
  exact FiveCycleImages.pendant_C_image o

theorem central_arc_image (o : Obs8) :
    (∀ p : Params, domain6 p → member6 (output6 p)) ∧
    (member6 o ↔ ∃! p : Params, domain6 p ∧ output6 p = o) := by
  exact FiveCycleImages.central_arc_image o

theorem full_image (j : Row) (rev : Bool) (u : CF) :
    (∀ p, rowDomain j p → fits j rev (render j rev p)) ∧
    (fits j rev u ↔ ∃! p, rowDomain j p ∧ render j rev p = u) := by
  exact FiveCycleImages.full_image j rev u

theorem effective_physical (j : Row) (v : Visible) (hv : interior v) :
    rowDomain j (effective j v) ∧ physical j (effective j v) = v := by
  exact FiveCycleImages.effective_physical j v hv

theorem physical_effective (j : Row) (p : Params) (hp : rowDomain j p) :
    interior (physical j p) ∧ effective j (physical j p) = p := by
  exact FiveCycleImages.physical_effective j p hp

theorem visible_image (j : Row) (rev : Bool) (u : CF) :
    (∀ v, interior v → fits j rev (render j rev (effective j v))) ∧
    (fits j rev u ↔ ∃! v, interior v ∧ render j rev (effective j v) = u) := by
  exact FiveCycleImages.visible_image j rev u

theorem strict_forced (j : Row) (rev : Bool) (v : Visible)
    (ht : 0 ≤ v.t) (hx : 0 ≤ v.x) (hz : 0 ≤ v.z) :
    fits j rev (render j rev (effective j v)) ↔ interior v := by
  exact FiveCycleImages.strict_forced j rev v ht hx hz

theorem window_of_fits (j : Row) (rev : Bool) (u : CF) (hu : fits j rev u) :
    window j (orient rev u) := by
  exact FiveCycleImages.window_of_fits j rev u hu

theorem only_root (j k : Row) (f g : Bool) (u : CF)
    (hu : fits j f u) (hw : window k (orient g u)) :
    archive j f = archive k g := by
  exact FiveCycleImages.only_root j k f g u hu hw

theorem root_separated (j : Row) (rev : Bool) (u : CF) (hu : fits j rev u) :
    u ∉ closure {v | ∃ (k : Row) (g : Bool), archive k g ≠ archive j rev ∧ fits k g v} := by
  exact FiveCycleImages.root_separated j rev u hu

theorem crossing_minimum (t x y : ℝ) (ht : unit t) (hx : unit x) (hy : unit y) :
    let c := t*x/3+(1-t)*y/3
    c < t*(1-2*x/3)+(1-t)*y/3 ∧ c < t*x/3+(1-t)*(1-2*y/3) := by
  exact FiveCycleImages.crossing_minimum t x y ht hx hy

theorem unique_hybrid {A : Type*} (prob : A → Fin 3 → ℝ) (a b : A)
    (hu : ∀ x, x ≠ a → ∃ i, ∀ j, j ≠ i → prob x i < prob x j)
    (ht : ∃ i k, i ≠ k ∧ (∀ j, prob b i ≤ prob b j) ∧ (∀ j, prob b k ≤ prob b j)) :
    b = a := by
  exact FiveCycleImages.unique_hybrid prob a b hu ht

theorem order_unique (b c d e : Fin 4)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (x y z X Y Z : ℝ) (h1 : y < x ∧ y < z) (h2 : Y < X ∧ Y < Z)
    (hw : weakCrossing b c d x y z) (hw' : weakCrossing c d e X Y Z) :
    (b = 0 ∧ c = 1 ∧ d = 2 ∧ e = 3) ∨ (b = 3 ∧ c = 2 ∧ d = 1 ∧ e = 0) := by
  exact FiveCycleImages.order_unique b c d e hbc hbd hcd hce hde x y z X Y Z h1 h2 hw hw'

theorem labeled_neighborhood (j : Row) (rev : Bool) (u : CF)
    (ho : strictOrder u) (hw : window j (orient rev u)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v : CF, dist v u < ε →
      ∀ (h : Fin 5) (b c d e : Fin 4) (k : Row) (g : Bool),
        compatible v h b c d e k g →
          h = 0 ∧ sameOrder b c d e ∧ archive k g = archive j rev := by
  exact FiveCycleImages.labeled_neighborhood j rev u ho hw

open MeasureTheory ProbabilityTheory

theorem box_risk {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hm : 0 < m)
    (Y : Fin 15 → Fin m → Ω → ℝ) (hy : ∀ j i, Measurable (Y j i))
    (hi : ∀ j, iIndepFun (Y j) μ)
    (hr : ∀ j i ω, Y j i ω ∈ Set.Icc 0 1) (v : CF)
    (hz : ∀ j i, (∫ ω, Y j i ω ∂μ) = v j)
    (r : ℝ) (hr0 : 0 ≤ r) (wrong : Set Ω)
    (hsafe : ∀ ω, (∀ j, |v j - (∑ i, Y j i ω) / (m : ℝ)| ≤ r) → ω ∉ wrong) :
    μ.real wrong ≤ 30 * Real.exp (-2 * (m : ℝ) * r^2) := by
  exact FiveCycleImages.box_risk μ hm Y hy hi hr v hz r hr0 wrong hsafe

end FiveCycleImagesChallenge
