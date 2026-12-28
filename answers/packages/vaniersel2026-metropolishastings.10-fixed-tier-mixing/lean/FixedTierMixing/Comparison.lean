module

public import FixedTierMixing.BoundDefs
public import FixedTierMixing.Lift

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing.Proof

open Finset
open scoped Classical

variable {V T : Type*} [Fintype V] [Fintype T] {N : V → Finset V} {L d : ℕ}
  {J : T → V} {μ : V → ℝ} {P : Kernel V} {K : Kernel T} {b A H : ℝ}

lemma split_variance (high : ∀ x, μ x ≤ H) (j : V → V) (f : V → ℝ) (c : ℝ) (h : 0 ≤ H) :
    second μ (fun x => f x - c) ≤
      2 * H * ((∑ x, (f (j x) - f x)^2) + ∑ x, (f (j x) - c)^2) := by
  unfold second
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun x _ => ?_
  refine (mul_le_mul_of_nonneg_right (high x) (sq_nonneg _)).trans ?_
  nlinarith only [mul_nonneg h (sq_nonneg (2 * f (j x) - f x - c))]

lemma endpoint_variance (g : MoveGraph N d) (a : V → T)
    (route : ∀ x, Reach N univ L x (J (a x))) (t : Comparison K (unitMass T) A)
    (f : V → ℝ) : ∃ c,
    (∑ x, (f (J (a x)) - c)^2) ≤ ballBound d L * (A * energy K (unitMass T) (f ∘ J)) := by
  obtain ⟨c,hc⟩ := t (f ∘ J)
  have h := bound_fibers a (ballBound d L) (fibers g route)
    (fun u => (f (J u) - c)^2) (fun _ => sq_nonneg _)
  refine ⟨c,h.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))⟩
  simpa only [second,unitMass,one_mul,Function.comp_apply] using hc

/-- `lem:comparison` -/
theorem route_comparison {V T : Type*} [Fintype V] [Fintype T]
    (N : V → Finset V) (P : Kernel V) (μ : V → ℝ) (p : Reversible P μ)
    (b H : ℝ) (hb : 0 < b) (hh : 0 ≤ H) (low : EdgeFloor P μ N b) (high : ∀ x, μ x ≤ H)
    (d L : ℕ) (g : MoveGraph N d) (J : T → V) (routes : Routes N J L)
    (K : Kernel T) (A C : ℝ) (ha : 0 ≤ A) (tree : Comparison K (unitMass T) A)
    (lift : ∀ f : V → ℝ, b * energy K (unitMass T) (f ∘ J) ≤ C * energy P μ f) :
    Comparison P μ (2 * H * ballBound d L * ((L : ℝ) + A * C) / b) := by
  choose a route using routes
  intro f
  obtain ⟨c,hc⟩ := endpoint_variance g a route tree f
  refine ⟨c,(split_variance high (J ∘ a) f c hh).trans ?_⟩
  have m := route_sum g p hb low route f
  have t := lift f
  have t' := mul_le_mul_of_nonneg_left t (show 0 ≤ (ballBound d L : ℝ) * A by positivity)
  have hc' := mul_le_mul_of_nonneg_left hc hb.le
  simp only [Function.comp_apply]
  rw [div_mul_eq_mul_div,le_div_iff₀ hb]
  nlinarith only [mul_le_mul_of_nonneg_left m hh,mul_le_mul_of_nonneg_left t' hh,
    mul_le_mul_of_nonneg_left hc' hh]

/-- `thm:mixing` -/
theorem master_comparison {V T : Type*} [Fintype V] [Fintype T] [DecidableEq V]
    (N : V → Finset V) (P : Kernel V) (μ : V → ℝ) (p : Reversible P μ)
    (b H : ℝ) (hb : 0 < b) (hh : 0 ≤ H) (low : EdgeFloor P μ N b) (high : ∀ x, μ x ≤ H)
    (d L : ℕ) (g : MoveGraph N d) (J : T → V) (routes : Routes N J L)
    (K U : Kernel T) (k : Markov K) (shape : T → Finset T)
    (B : ℕ) (α A : ℝ) (ha : 0 ≤ α) (hp : 0 ≤ A)
    (lift : TreeLift N J K U shape B α) (tree : Comparison K (unitMass T) A) :
    Comparison P μ (comparisonFactor d L B α A H b) := by
  exact route_comparison N P μ p b H hb hh low high d L g J routes K A _ hp tree
    (tree_comparison N P μ p b hb low J K U k shape B α ha lift)

end FixedTierMixing.Proof
