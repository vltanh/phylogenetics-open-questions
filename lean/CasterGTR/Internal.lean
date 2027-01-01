module

public import CasterGTR.Pair
public import CasterGTR.History
public import Mathlib.LinearAlgebra.Trace

/-! # Resolving the internal edge into exponential modes -/

@[expose] public noncomputable section

open Finset Phylogenetics
open Real (exp exp_pos add_one_le_exp)

namespace CasterGTR

variable {α : Type*} [Fintype α] [DecidableEq α]
  {π : α → ℝ} {Q : Matrix α α ℝ} {b : Module.Basis α ℝ (α → ℝ)} {f : α → ℝ}

def RepeatedRate (Q : Matrix α α ℝ) : Prop :=
  ∃ (r : ℝ) (u v : α → ℝ), Repeated.Mode Q r u ∧ Repeated.Mode Q r v ∧
    LinearIndependent ℝ ![u,v]

/-- The trace reads the transition factors with multiplicity. -/
theorem trace_expand (hm : ∀ i, Repeated.Mode Q (f i) (b i)) (t : ℝ) :
    (transition Q t).trace = ∑ i, exp (-f i * t) := by
  rw [← Matrix.trace_toLin'_eq, LinearMap.trace_eq_matrix_trace ℝ b]
  refine sum_congr rfl fun i _ => ?_
  have hi : (transition Q t).toLin' (b i) = exp (-(f i * t)) • b i := by
    funext j
    exact (hm i).transition_eq t j
  change LinearMap.toMatrix b b _ i i = _
  simp [LinearMap.toMatrix_apply, hi, neg_mul]

/-- No eigenfunction grows, since each term is at most the trace and the
trace is bounded by the number of states. -/
theorem decay_nonneg (hQ : IsRateMatrix Q) (hm : ∀ i, Repeated.Mode Q (f i) (b i))
    (i : α) : 0 ≤ f i := by
  by_contra! h
  have hp := neg_pos.mpr h
  let n := (Fintype.card α : ℝ)
  let t := n / (-f i)
  have ht : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) hp.le
  have hbound := (trace_bound hQ ht).2
  rw [trace_expand hm] at hbound
  have hle : exp (-f i * t) ≤ n :=
    (single_le_sum (f := fun j => exp (-f j * t))
      (fun j _ => (exp_pos _).le) (mem_univ i)).trans hbound
  rw [show -f i * t = n from mul_div_cancel₀ n hp.ne'] at hle
  linarith [add_one_le_exp n]

omit [DecidableEq α] in
/-- The coordinates of the product on the far side are paired with the
product on the near side using the stationary measure. -/
def link (π : α → ℝ) (b : Module.Basis α ℝ (α → ℝ)) (m : Modes α)
    (q : Fin 3) (h : α) : ℝ :=
  ∑ u, π u * (b (m 0) u * b (m (mate 0 q)) u) *
    ((b.repr (fun v => b (m (mate 0 (q+1))) v * b (m (mate 0 (q+2))) v) h) * b h u)

private theorem expand_transition (hm : ∀ i, Repeated.Mode Q (f i) (b i))
    (g : α → ℝ) (u : α) (x : ℝ) :
    ∑ v, transition Q x u v * g v =
      ∑ h, (b.repr g h * b h u) * exp (-f h * x) := by
  have hv (v : α) : g v = ∑ h, b.repr g h * b h v := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      (congrFun (b.sum_repr g) v).symm
  calc
    _ = ∑ v, ∑ h, b.repr g h * (transition Q x u v * b h v) := by
      refine sum_congr rfl fun v _ => ?_
      conv_lhs => rw [hv v, mul_sum]
      exact sum_congr rfl fun h _ => by ring
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun h _ => ?_
      rw [← mul_sum, (hm h).transition_eq, neg_mul]
      ring

/-- Each internal mode contributes one exponential in the length of the edge. -/
theorem internal_expand (hm : ∀ i, Repeated.Mode Q (f i) (b i))
    (π : α → ℝ) (m : Modes α) (x : ℝ) (q : Fin 3) :
    internal (joint π Q) b m x q = ∑ h, link π b m q h * exp (-f h * x) := by
  let g := fun v => b (m (mate 0 (q+1))) v * b (m (mate 0 (q+2))) v
  simp only [link, sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  let pre := π u * (b (m 0) u * b (m (mate 0 q)) u)
  change (∑ v, π u * transition Q x u v * _) = ∑ h, pre * (b.repr g h * b h u) * _
  calc
    _ = pre * ∑ v, transition Q x u v * g v := by
      rw [mul_sum]
      exact sum_congr rfl fun v _ => by dsimp [pre, g]; ring
    _ = _ := by
      rw [expand_transition hm, mul_sum]
      exact sum_congr rfl fun h _ => by ring

/-- A term in the site expectation, with a specified internal mode. -/
def component (f : α → ℝ) (m : Modes α) (k : Fin 3 → ℝ) (h : α) (g : History.Raw) : ℝ :=
  k g.1 * exp (-f h * g.2.2) * pendant f m g.2.1

theorem pattern_components (hm : ∀ i, Repeated.Mode Q (f i) (b i))
    (π : α → ℝ) (W : Pattern α → ℝ) (g : History.Raw) :
    patternMean π Q W g.1 g.2.1 g.2.2 =
      ∑ m, coefficients b W m *
        ∑ h, component f m (fun q => link π b m q h) h g := by
  rw [spectral_expansion hm]
  refine sum_congr rfl fun m _ => ?_
  rw [internal_expand hm, mul_assoc, sum_mul]
  rfl

end CasterGTR
