module
public import ClockRegions.Region
import Mathlib.Tactic
@[expose] public noncomputable section
namespace ClockRegions
open Finset Filter Topology
open scoped Classical

variable {X : Type} [Fintype X]

theorem extend_expect (S : Set (X → ℝ)) (f : X → ℝ) (r : ℝ)
    (h : ∀ p ∈ S, expect p f ≤ r) (q : X → ℝ) (hq : q ∈ closure (convexHull ℝ S)) :
    expect q f ≤ r := by
  have lin : IsLinearMap ℝ (fun p => expect p f) :=
    ⟨fun p q => by simp only [expect, Pi.add_apply, add_mul, sum_add_distrib],
     fun c p => by simp only [expect, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc]⟩
  have cont : Continuous (fun p => expect p f) := by unfold expect; fun_prop
  exact closure_minimal (convexHull_min (fun _ hp => h _ hp) (convex_halfSpace_le lin r))
    (isClosed_le cont continuous_const) hq

theorem extend_event (S : Set (X → ℝ)) (E : X → Prop) (r : ℝ)
    (h : ∀ p ∈ S, eventMass p E ≤ r) (q : X → ℝ) (hq : q ∈ closure (convexHull ℝ S)) :
    eventMass q E ≤ r := by
  have eq (p : X → ℝ) : eventMass p E = expect p (fun x => if E x then 1 else 0) := by
    simp [eventMass,expect,sum_filter]
  rw [eq]
  exact extend_expect _ _ _ (fun p hp => (eq p).ge.trans (h p hp)) q hq

theorem dual_bound (p q g h : X → ℝ) (hp : law p) (hq : law q)
    (pos : ∀ x, 0 < g x ∧ g x * h x = 1) (r : ℝ)
    (u : expect p g ≤ r) (v : expect q h ≤ r) : affinity p q ≤ r := by
  have lim : 2 * affinity p q ≤ expect p g + expect q h := by
    unfold affinity expect
    rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro x _
    have eq := (pos x).2
    have z := sq_nonneg (Real.sqrt (p x) * g x - Real.sqrt (q x))
    rw [sub_sq, mul_pow,Real.sq_sqrt (hp.1 x),Real.sq_sqrt (hq.1 x)] at z
    apply le_of_mul_le_mul_right _ (pos x).1
    nlinarith only [z, congrArg (q x * ·) eq]
  linarith

variable {I : Type} [Fintype I] {D : I → Type} [∀ i, Fintype (D i)]

theorem tensor_expect (p g : ∀ i, D i → ℝ) :
    expect (fun x : ∀ i, D i => ∏ i, p i (x i)) (fun x => ∏ i, g i (x i)) =
      ∏ i, expect (p i) (g i) := by
  unfold expect
  rw [Fintype.prod_sum]
  simp only [prod_mul_distrib]

theorem tensor_affinity (p q : ∀ i, D i → ℝ) (hp : ∀ i, law (p i)) (hq : ∀ i, law (q i)) :
    affinity (fun x : ∀ i, D i => ∏ i, p i (x i)) (fun x => ∏ i, q i (x i)) =
      ∏ i, affinity (p i) (q i) := by
  unfold affinity
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro x _
  rw [prod_mul_distrib, Real.sqrt_prod _ (fun i _ => (hp i).1 (x i)),
    Real.sqrt_prod _ (fun i _ => (hq i).1 (x i))]

end ClockRegions
