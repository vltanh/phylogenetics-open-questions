module

public import LinkedConcordance.Pair
public import LinkedConcordance.Integration

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace LinkedConcordance


variable {n m p k : ℕ}

lemma event_sum (r : Rates m p k) (u : World n m p) (f : State n m p → ℝ) :
    ∑ v, r.flow u v * f v.val =
      ∑ e, if allowed u e then r.intensity e * f (nextState u.val e) else 0 := by
  simp only [Rates.flow, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : allowed u e
  · have hv : (nextState u.val e).Valid := by
      cases e with
      | coal b c => exact (valid_merge u.property h.1 h.2.1 h.2.2).1
      | cross b d => exact valid_split u.property h.1 _ h.2.1 h.2.2
    let w : World n m p := ⟨nextState u.val e, hv⟩
    have he (v : World n m p) : accepts u v e ↔ w = v :=
      ⟨fun hv' => Subtype.ext hv'.2, fun eq => ⟨h, congrArg Subtype.val eq⟩⟩
    simp [he, h, w]
  · simp [accepts, h]

lemma graph_closed (r : Rates m p k) (same : ∀ x y, 0 < r.coal x y → x = y)
    (L : ℝ) (labels : Samples n → Fin p) (u v : World n m p)
    (hu : stationed u.val labels) (hv : r.graph L false u v ≠ 0) :
    stationed v.val labels := by
  by_cases h : u = v
  · exact h ▸ hu
  by_contra ht
  have hz : r.flow u v = 0 := by
    refine Finset.sum_eq_zero fun e _ => ?_
    split
    · rename_i he
      apply le_antisymm _ (intensity_nonneg _ _)
      by_contra! hr
      exact ht (he.2 ▸ event_labels _ same _ _ hu _ he.1 hr)
    · rfl
  apply hv
  simp [Rates.graph, h, hz, Matrix.one_apply]

lemma pair_step (r : Rates m p k) (L : ℝ) (labels : Samples n → Fin p)
    (l : Loci m) (i j : Samples n) (u : World n m p) (hu : stationed u.val labels) :
    (r.graph L false).mulVec
      (fun v : World n m p => if joined v.val l i j then 0 else 1) u =
      (1 - ((r.coal (labels i) (labels j) + r.coal (labels j) (labels i)) / 2) / L) *
      (if joined u.val l i j then 0 else 1) := by
  let f (s : State n m p) : ℝ := if joined s l i j then 0 else 1
  have ht : terminal u → joined u.val l i j := by
    intro he
    obtain ⟨b, hb, hi⟩ := (u.property.2 l i).exists
    exact ⟨b, hb, hi, by rw [terminal_all u he hb]; exact Finset.mem_univ _⟩
  cases he : terminal u with
  | true =>
    simp only [Matrix.mulVec, dotProduct, Rates.graph, Matrix.of_apply, he,
      Bool.false_eq_true, ite_false, ite_true, Matrix.one_apply, ite_mul,
      zero_mul, Fintype.sum_ite_eq, ht he, mul_zero]
  | false =>
    have eq : (r.graph L false).mulVec (fun v => f v.val) u =
        (1 - r.out u / L) * f u.val +
          (∑ e, if allowed u e then r.intensity e * f (nextState u.val e) else 0) / L := by
      rw [← event_sum]
      simp only [Matrix.mulVec, dotProduct, Rates.graph, Matrix.of_apply, he,
        Bool.false_eq_true, ite_false, add_mul, ite_mul, zero_mul,
        Finset.sum_add_distrib, Fintype.sum_ite_eq, div_mul_eq_mul_div, ← Finset.sum_div]
    change (r.graph L false).mulVec (fun v => f v.val) u = _ * f u.val
    rw [eq]
    by_cases h : joined u.val l i j
    · simp [f, h, joined_persists _ _ _ _ h]
    have hsum : (∑ e, if allowed u e then r.intensity e * f (nextState u.val e) else 0) =
        r.out u - (r.coal (labels i) (labels j) + r.coal (labels j) (labels i)) / 2 := by
      rw [← pair_rate _ _ _ hu l i j h, Rates.out, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases ha : allowed u e <;> by_cases hj : joined (nextState u.val e) l i j <;>
        simp [f, ha, hj]
    rw [hsum, show f u.val = 1 from ite_eq_right h]
    ring

/-- `prop:hazard` The actual epoch matrix gives exponential separation survival at the focal pair rate. -/
theorem pair_survival (r : Rates m p k) (same : ∀ x y, 0 < r.coal x y → x = y)
    (L t : ℝ) (hL : 0 < L) (labels : Samples n → Fin p) (l : Loci m)
    (i j : Samples n) (u : World n m p) (hu : stationed u.val labels) :
    HasSum (fun b : ℕ => poissonTerm (L * t) b * (r.graph L false ^ b).mulVec
        (fun v : World n m p => if joined v.val l i j then 0 else 1) u)
      (Real.exp (-((r.coal (labels i) (labels j) + r.coal (labels j) (labels i)) / 2) * t) *
        (if joined u.val l i j then 0 else 1)) := by
  exact constant_hazard _ {x : World n m p | stationed x.val labels}
    (fun x hx y => graph_closed _ same _ _ x y hx) _ _ _ _ hL
    (fun x hx => pair_step r L labels l i j x hx) u hu

end LinkedConcordance
