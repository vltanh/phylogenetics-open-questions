module
public import JointNeutrality.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace JointNeutrality
open Finset
open scoped Classical

variable {X : Type} [Fintype X]

theorem two_rates (α u : ℝ) (ha : 0 < α) (hb : α < 1) (hu : 0 < u) (hv : u < 1) :
    0 ≤ miss α u ∧ miss α u < hit α u ∧ hit α u ≤ 1 ∧
    payoff u (hit α u) (miss α u) = α := by
  by_cases h : α ≤ u
  · rw [miss, hit, ite_eq_left h, ite_eq_left h]
    refine ⟨le_rfl, div_pos ha hu, (div_le_one hu).mpr h, ?_⟩
    rw [payoff, mul_div_cancel₀ _ hu.ne', mul_zero, add_zero]
  rw [miss, hit, ite_eq_right h, ite_eq_right h]
  have pos := sub_pos.mpr hv
  refine ⟨div_nonneg (sub_nonneg.mpr (le_of_not_ge h)) pos.le,
    (div_lt_one pos).mpr (sub_lt_sub_right hb u), le_rfl, ?_⟩
  rw [payoff, mul_one, mul_div_cancel₀ _ pos.ne', add_sub_cancel]

theorem sharp (α u q a b : ℝ) (ha : 0 < α) (hb : α < 1) (hu : 0 < u)
    (hv : u < 1) (alt : u ≤ q) (upper : q ≤ 1)
    (a1 : a ≤ 1) (b0 : 0 ≤ b) (size : payoff u a b ≤ α) :
    payoff q a b ≤ payoff q (hit α u) (miss α u) := by
  have full := (two_rates α u ha hb hu hv).2.2.2
  have gain := sub_nonneg.mpr alt
  by_cases h : α ≤ u
  · have off : miss α u = 0 := ite_eq_left h
    have scaled := mul_le_mul_of_nonneg_left (size.trans_eq full.symm) (hu.le.trans alt)
    apply le_of_mul_le_mul_left _ hu
    rw [off] at scaled ⊢
    unfold payoff at scaled ⊢
    linarith only [scaled, mul_nonneg gain b0]
  have on : hit α u = 1 := ite_eq_right h
  have scaled := mul_le_mul_of_nonneg_left (size.trans_eq full.symm) (sub_nonneg.mpr upper)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hv)
  rw [on] at scaled ⊢
  unfold payoff at scaled ⊢
  linarith only [scaled, mul_nonneg gain (sub_nonneg.mpr a1)]

theorem event_identity (p : X → ℝ) (hp : law p) (D : X → Prop) (α u : ℝ) :
    mean p (eventRule D α u) = payoff (eventMass p D) (hit α u) (miss α u) := by
  have expand (x : X) : p x * eventRule D α u x =
      (if D x then p x else 0) * (hit α u - miss α u) + p x * miss α u := by
    unfold eventRule
    split <;> ring
  simp only [mean, expand, sum_add_distrib, ← sum_mul, ← sum_filter, hp.2, payoff, eventMass]
  ring

theorem robust (p q : X → ℝ) (hp : law p) (hq : law q) (D : X → Prop)
    (α u : ℝ) (ha : 0 < α) (hb : α < 1) (hu : 0 < u) (hv : u < 1)
    (bound : eventMass p D ≤ u) (alt : u < eventMass q D) :
    rule (eventRule D α u) ∧ mean p (eventRule D α u) ≤ α ∧
    α < mean q (eventRule D α u) := by
  obtain ⟨low, gap, high, full⟩ := two_rates α u ha hb hu hv
  have increasing : StrictMono (fun t => payoff t (hit α u) (miss α u)) := by
    intro a b h
    dsimp only [payoff]
    linarith only [mul_pos (sub_pos.mpr h) (sub_pos.mpr gap)]
  rw [event_identity p hp, event_identity q hq]
  refine ⟨?_, (increasing.monotone bound).trans_eq full, full.symm.trans_lt (increasing alt)⟩
  intro x
  unfold eventRule
  split
  · exact ⟨low.trans gap.le, high⟩
  exact ⟨low, gap.le.trans high⟩

end JointNeutrality
