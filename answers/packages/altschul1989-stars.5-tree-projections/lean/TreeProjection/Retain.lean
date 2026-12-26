module
public import TreeProjection.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace TreeProjection
open Finset
open scoped Classical

variable {V E I : Type}

variable {P Q : Problem V E} {pi : V → V} {B : ℝ} {ok : V → Prop}

theorem join_route {u v w : V} {a b : E → ℝ}
    (f : Route P ok u v a) (g : Route P ok v w b) : Route P ok u w (a+b) := by
  induction f with
  | nil => rwa [zero_add]
  | cons hu h _ ih =>
    rw [add_assoc]
    exact .cons hu h (ih g)

private theorem retain_segment (safe : Safe P B ok) {u v : V} {a p q : E → ℝ}
    (r : Route P allCells u v a) (pre : Route P allCells P.src u p)
    (post : Route P allCells v P.dst q) (cap : cost P.edges (p + (a + q)) ≤ B) :
    Route P ok u v a := by
  induction r generalizing p with
  | nil u _ =>
    rw [zero_add] at cap
    exact .nil u (safe u ⟨_, ⟨_, _, pre, post, rfl⟩, cap⟩)
  | @cons u v w a b hu h r ih =>
    rw [add_assoc a b q] at cap
    have keep : ok u :=
      safe u ⟨_, ⟨_, _, pre, .cons hu h (join_route r post), rfl⟩, cap⟩
    have edge : Route P allCells u v a := by
      simpa using Route.cons hu h (Route.nil v trivial)
    refine .cons keep h (ih (join_route pre edge) post ?_)
    rwa [add_assoc p a]

theorem retained (safe : Safe P B ok) {v : V} {a : E → ℝ}
    (h : Through P allCells v a) (cap : cost P.edges a ≤ B) : Through P ok v a := by
  obtain ⟨b, c, f, g, rfl⟩ := h
  exact ⟨b, c, retain_segment safe f (.nil P.src trivial) g (by rwa [zero_add]),
    retain_segment safe g f (.nil P.dst trivial) (by rwa [add_zero]), rfl⟩

private theorem unrestricted {u v : V} {a : E → ℝ} (h : Route P ok u v a) :
    Route P allCells u v a := by
  induction h with
  | nil u _ => exact .nil u trivial
  | cons _ arc _ ih => exact .cons trivial arc ih

theorem exact_inside (safe : Safe P B ok) (f : V → ℝ) («calc» : Inside P ok B f) :
    Correct P B f := by
  constructor
  · exact fun v a h cap => «calc».1 v a (retained safe h cap) cap
  · intro v hv
    obtain ⟨a, ⟨b, c, pre, post, ha⟩, hcost⟩ := «calc».2 v hv
    exact ⟨a, ⟨b, c, unrestricted pre, unrestricted post, ha⟩, hcost⟩

end TreeProjection
