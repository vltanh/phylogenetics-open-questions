module

public import SignedParsimony.Slack

set_option autoImplicit false

@[expose] public section

namespace SignedParsimony

open Finset Relation
open scoped Classical

/-- `lem:square` -/
theorem metric_extension (R : Finset Row) (F : Finset Atom) (x : Bits) (h : satisfies R x) :
    ∃ z : Coloring, z.read = x ∧ metricCost R F z = baseline R F + mass x F := by
  have per (r : Row) : ∃ f : Bits, r ∈ R →
      mass x r.lhs + (if r.le then mass f r.rhs else 0) = mass x r.rhs := by
    by_cases hr : r ∈ R
    · obtain ⟨f,hf⟩ := choose_slack r x (h.2 r hr)
      exact ⟨f,fun _ => hf⟩
    exact ⟨x,fun k => (hr k).elim⟩
  choose f hf using per
  have hx := fill_read x f h.1
  refine ⟨fill x f,hx,?_⟩
  have eq : (∑ r ∈ R, r.cost (fill x f)) = ∑ r ∈ R, r.base := by
    refine sum_congr rfl ?_
    intro r hr
    have hr' := hf r hr
    have hz : r.imbalance (fill x f) = 0 := by
      rw [imbalance_eq,hx,fill_reserve]
      split_ifs at * <;> omega
    have hc := fill_exact x f r
    simpa [hz] using hc
  rw [metricCost,eq,hx,baseline,add_comm]

/-- `lem:square` -/
theorem metric_projection (R : Finset Row) (F : Finset Atom) (z : Coloring)
    (bound : metricCost R F z ≤ baseline R F + F.card) :
    satisfies R z.read ∧ metricCost R F z = baseline R F + mass z.read F := by
  have low : (∑ r ∈ R, r.base) ≤ ∑ r ∈ R, r.cost z :=
    sum_le_sum fun r _ => row_floor r z
  have eq : (∑ r ∈ R, r.base) = ∑ r ∈ R, r.cost z := by
    by_contra h
    have step := Nat.mul_le_mul_left (F.card + 1) (Nat.succ_le_of_lt (lt_of_le_of_ne low h))
    rw [Nat.mul_succ] at step
    unfold baseline metricCost at bound
    omega
  refine ⟨⟨read_one z,?_⟩,?_⟩
  · intro r hr
    apply row_tight
    by_contra hn
    have bad := sum_lt_sum (s:=R) (f:=Row.base) (g:=fun a => a.cost z)
      (fun a _ => row_floor a z) ⟨r,hr,lt_of_le_of_ne (row_floor r z) (Ne.symm hn)⟩
    exact bad.ne eq
  rw [metricCost,← eq,baseline,add_comm]

end SignedParsimony
