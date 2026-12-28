module
public import TreeProjection.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace TreeProjection
open Finset
open scoped Classical

variable {V E I : Type}

variable {P Q : Problem V E} {pi : V → V} {B : ℝ} {ok : V → Prop}

theorem route_nn {u v : V} {a : E → ℝ} (h : Route P ok u v a) (e : E) :
    0 ≤ a e := by
  induction h with
  | nil => exact le_rfl
  | cons _ step _ ih => exact add_nonneg (P.nn _ _ _ step e) ih

theorem thru_nn {v : V} {a : E → ℝ} (h : Through P ok v a) (e : E) :
    0 ≤ a e := by
  obtain ⟨b, c, f, g, rfl⟩ := h
  exact add_nonneg (route_nn f e) (route_nn g e)

private lemma route_cost_add (S : Finset E) (a b : E → ℝ) :
    cost S (a + b) = cost S a + cost S b := by
  simp only [cost, Pi.add_apply, sum_add_distrib]

theorem project_route (pr : Projection P Q pi) {u v : V} {a : E → ℝ}
    (h : Route P allCells u v a) :
    ∃ b, Route Q allCells (pi u) (pi v) b ∧ cost Q.edges b ≤ cost Q.edges a := by
  induction h with
  | nil u _ =>
    exact ⟨0, Route.nil (pi u) trivial, le_rfl⟩
  | @cons u v w a b _ step _ ih =>
    obtain ⟨d, tail, hd⟩ := ih
    rw [route_cost_add]
    rcases pr.step u v a step with heq | ⟨c, arc, hc⟩
    · have hnonneg : 0 ≤ cost Q.edges a :=
        sum_nonneg fun e _ => P.nn u v a step e
      rw [heq]
      exact ⟨d, tail, hd.trans (le_add_of_nonneg_left hnonneg)⟩
    · refine ⟨c + d, Route.cons trivial arc tail, ?_⟩
      rw [route_cost_add]
      exact add_le_add hc hd

theorem project_through (pr : Projection P Q pi) {v : V} {a : E → ℝ}
    (h : Through P allCells v a) :
    ∃ b, Through Q allCells (pi v) b ∧ cost Q.edges b ≤ cost Q.edges a := by
  obtain ⟨b, c, f, g, rfl⟩ := h
  obtain ⟨b', f', hb⟩ := project_route pr f
  obtain ⟨c', g', hc⟩ := project_route pr g
  rw [pr.start] at f'
  rw [pr.finish] at g'
  refine ⟨b' + c', ⟨b', c', f', g', rfl⟩, ?_⟩
  rw [route_cost_add, route_cost_add]
  exact add_le_add hb hc

end TreeProjection
