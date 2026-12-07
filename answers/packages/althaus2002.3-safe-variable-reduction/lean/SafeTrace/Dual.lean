module

public import SafeTrace.Defs

@[expose] public section

open scoped BigOperators

namespace SafeTrace

private theorem priced_objective_le {V I J : Type*} [Fintype V] [Fintype I] [Fintype J]
    (lp : LP V I J) (lam : I → ℝ) (nu : J → ℝ) (hLam : ∀ i, 0 ≤ lam i)
    (x : V → ℝ) (hx : Feasible lp x) :
    objective lp x ≤ rowRhs lp lam nu + ∑ v, residual lp lam nu v * x v := by
  have hDecomp : objective lp x =
      (∑ i, (∑ v, lp.A i v * x v) * lam i) +
      (∑ j, (∑ v, lp.E j v * x v) * nu j) + ∑ v, residual lp lam nu v * x v := by
    unfold objective residual
    simp_rw [Finset.sum_mul, sub_mul, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (s := (Finset.univ : Finset I)),
      Finset.sum_comm (s := (Finset.univ : Finset J))]
    have hI : (∑ v, ∑ i, lp.A i v * x v * lam i) =
        ∑ v, ∑ i, lp.A i v * lam i * x v := by
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun i _ => ?_
      ring
    have hJ : (∑ v, ∑ j, lp.E j v * x v * nu j) =
        ∑ v, ∑ j, lp.E j v * nu j * x v := by
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hI, hJ]
    simp_rw [Finset.sum_mul]
    ring
  have hI : (∑ i, (∑ v, lp.A i v * x v) * lam i) ≤ ∑ i, lp.b i * lam i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hx.2.1 i) (hLam i)
  have hJ : (∑ j, (∑ v, lp.E j v * x v) * nu j) = ∑ j, lp.d j * nu j :=
    Finset.sum_congr rfl fun j _ => by rw [hx.2.2 j]
  rw [hDecomp, hJ, rowRhs]
  linarith

private theorem point_box_bound {r x : ℝ} (hlo : 0 ≤ x) (hhi : x ≤ 1) :
    r * x ≤ max 0 r := by
  rcases le_total 0 r with h | h
  · rw [max_eq_right h]
    have h' := mul_le_mul_of_nonneg_left hhi h
    simpa using h'
  · rw [max_eq_left h]
    exact mul_nonpos_of_nonpos_of_nonneg h hlo

/-- Theorem 3, the full-variable dual bound. -/
theorem fullDualBound {V I J : Type*} [Fintype V] [Fintype I] [Fintype J]
    (lp : LP V I J) (lam : I → ℝ) (nu : J → ℝ) (hLam : ∀ i, 0 ≤ lam i)
    (x : V → ℝ) (hx : Feasible lp x) :
    objective lp x ≤ boxBound lp lam nu := by
  apply (priced_objective_le lp lam nu hLam x hx).trans
  unfold boxBound
  exact add_le_add_right (Finset.sum_le_sum fun v _ =>
    point_box_bound (hx.1 v).1 (hx.1 v).2) _

/-- Theorem 3, the forced-one version used for permanent fixing. -/
theorem forcedDualBound {V I J : Type*} [Fintype V] [Fintype I] [Fintype J]
    (lp : LP V I J) (lam : I → ℝ) (nu : J → ℝ) (hLam : ∀ i, 0 ≤ lam i)
    (x : V → ℝ) (hx : Feasible lp x) (v : V) (hv : x v = 1) :
    objective lp x ≤ boxBound lp lam nu - max 0 (-residual lp lam nu v) := by
  classical
  apply (priced_objective_le lp lam nu hLam x hx).trans
  unfold boxBound
  have h1 := Finset.sum_erase_add (s := (Finset.univ : Finset V))
    (fun a => residual lp lam nu a * x a) (Finset.mem_univ v)
  have h2 := Finset.sum_erase_add (s := (Finset.univ : Finset V))
    (fun a => max 0 (residual lp lam nu a)) (Finset.mem_univ v)
  rw [← h1, ← h2, hv, mul_one]
  have hRem :
      (∑ a ∈ (Finset.univ : Finset V).erase v, residual lp lam nu a * x a) ≤
        ∑ a ∈ (Finset.univ : Finset V).erase v, max 0 (residual lp lam nu a) :=
    Finset.sum_le_sum fun a _ => point_box_bound (hx.1 a).1 (hx.1 a).2
  rcases le_total 0 (residual lp lam nu v) with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h)]
    linarith
  · rw [max_eq_left h, max_eq_right (neg_nonneg.mpr h)]
    linarith

/-- Theorem 3, full row feasibility and nonpositive omitted residuals certify the optimum. -/
theorem pricedOptimum {V I J : Type*} [Fintype V] [Fintype I] [Fintype J]
    (lp : LP V I J) (S : Finset V) (lam : I → ℝ) (nu : J → ℝ)
    (hLam : ∀ i, 0 ≤ lam i) (x : V → ℝ) (_hx : Feasible lp x)
    (hprice : ∀ v ∉ S, residual lp lam nu v ≤ 0)
    (hdual : objective lp x = rowRhs lp lam nu + ∑ v ∈ S, max 0 (residual lp lam nu v)) :
    ∀ y, Feasible lp y → objective lp y ≤ objective lp x := by
  intro y hy
  apply (fullDualBound lp lam nu hLam y hy).trans
  rw [boxBound, hdual]
  rw [Finset.sum_subset (Finset.subset_univ S) (fun v _ hv => max_eq_left (hprice v hv))]

end SafeTrace
