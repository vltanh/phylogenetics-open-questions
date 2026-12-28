module

public import SpectralRecovery.Paths

set_option autoImplicit false

@[expose] public section

namespace SpectralRecovery.Marked
noncomputable section
open scoped Classical

open MeasureTheory Sequence

variable {X R : Finset ℝ} {a : ℝ} {b : Option ℝ} {f : ℝ → ℝ}

theorem active_interval (a r : ℝ) (b : Option ℝ) (k : ℕ) :
    (fun t => (ExpEdge.mk 1 a b 1).life.indicator (wait r) t * Real.exp (-t)^k) =
      fun t => (ExpEdge.mk r a b 1).coeff t * Real.exp (-r*t) * Real.exp (-1*t)^k := by
  funext t
  have he : (ExpEdge.mk 1 a b 1).life = (ExpEdge.mk r a b 1).life := rfl
  rw [he]
  by_cases h : (ExpEdge.mk r a b 1).Active t
  · rw [Set.indicator_of_mem (show t ∈ (ExpEdge.mk r a b 1).life from h)]
    simp [ExpEdge.coeff,h,wait]
  rw [Set.indicator_of_notMem (show t ∉ (ExpEdge.mk r a b 1).life from h)]
  simp [ExpEdge.coeff,h]

theorem integrate_wait (ha : Real.exp (-a) ∈ X)
    (hb : ∀ d, b = some d → a < d ∧ Real.exp (-d) ∈ X)
    (r : ℝ) (hr : r ∈ R) (pos : 0 < r) :
    (∀ k : ℕ, Integrable (fun t =>
      (ExpEdge.mk 1 a b 1).life.indicator (wait r) t * Real.exp (-t)^k)) ∧
    Fractions X R (integrate a b (wait r)) := by
  have hv : (ExpEdge.mk r a b 1).Valid :=
    ⟨pos,one_pos, fun d h => (hb d h).1⟩
  have eq : integrate a b (wait r) = (pieceFromEdge 1 (ExpEdge.mk r a b 1)).sample := by
    funext k
    rw [integrate, active_interval,edge_power_integral _ hv one_pos]
  constructor
  · intro k
    rw [active_interval]
    exact edge_power_integrable _ hv one_pos k
  rw [eq]
  have first := (Fractions.basis _ _ ha hr).scale (Real.exp (-r*a))
  cases b with
  | none =>
      convert first using 1
      funext k
      simp [pieceFromEdge,LaplacePiece.sample,mul_div_assoc]
  | some d =>
      have last := (Fractions.basis _ _ (hb d rfl).2 hr).scale (-Real.exp (-r*d))
      convert first.add last using 1
      funext k
      simp [pieceFromEdge,LaplacePiece.sample,add_div,mul_div_assoc,sub_eq_add_neg,neg_div]

theorem integrate_span (ha : Real.exp (-a) ∈ X)
    (hb : ∀ d, b = some d → a < d ∧ Real.exp (-d) ∈ X)
    (pos : ∀ r ∈ R, 0 < r) (he : Expansion R f) :
    (∀ k : ℕ, Integrable (fun t =>
      (ExpEdge.mk 1 a b 1).life.indicator f t * Real.exp (-t)^k)) ∧
    Fractions X R (integrate a b f) := by
  induction he with
  | basis r hr => exact integrate_wait ha hb _ hr (pos r hr)
  | @add f g _ _ ih jh =>
      have eq (k : ℕ) :
          (fun t => (ExpEdge.mk 1 a b 1).life.indicator (fun x => f x + g x) t * Real.exp (-t)^k) =
          fun t => (ExpEdge.mk 1 a b 1).life.indicator f t * Real.exp (-t)^k +
            (ExpEdge.mk 1 a b 1).life.indicator g t * Real.exp (-t)^k := by
        funext t
        unfold Set.indicator
        split <;> simp [add_mul]
      constructor
      · intro k
        rw [eq]
        exact (ih.1 k).add (jh.1 k)
      have h : integrate a b (fun x => f x + g x) =
          fun k => integrate a b f k + integrate a b g k := by
        funext k
        rw [integrate,eq,integral_add (ih.1 k) (jh.1 k)]
        rfl
      rw [h]
      exact ih.2.add jh.2
  | @scale c f _ ih =>
      have eq (k : ℕ) :
          (fun t => (ExpEdge.mk 1 a b 1).life.indicator (fun x => c*f x) t * Real.exp (-t)^k) =
          fun t => c*((ExpEdge.mk 1 a b 1).life.indicator f t * Real.exp (-t)^k) := by
        funext t
        unfold Set.indicator
        split <;> simp [mul_assoc]
      constructor
      · intro k
        rw [eq]
        exact (ih.1 k).const_mul c
      have h : integrate a b (fun x => c*f x) = fun k => c*integrate a b f k := by
        funext k
        rw [integrate,eq,integral_const_mul]
        rfl
      rw [h]
      exact ih.2.scale c

/-- `thm:axis` Integration over the marked coalescence age gives a sum of fractions with positive shifts. -/
theorem axis_fractions {f : Sequence} (pos : ∀ r ∈ R, 0 < r) (h : Axis X R f) :
    Fractions X R f := by
  induction h with
  | zero => exact .zero
  | term a b P Q l g ha hb _ pre post diff =>
      exact (integrate_span ha hb pos (phase_expansion a b (path_expansion pre)
        (path_expansion post) (fun u hu v hv => (diff u hu v hv).2))).2
  | add _ _ ih jh => exact .add ih jh
  | scale c _ ih => exact .scale c ih

end
end SpectralRecovery.Marked
