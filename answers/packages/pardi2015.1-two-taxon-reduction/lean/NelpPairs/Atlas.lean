import NelpPairs.Construction
import NelpPairs.Collision
import NelpPairs.Observe

open scoped Classical
noncomputable section

namespace NelpPairs.Mixed

open Trace
variable {w : Params} {b : Bool} {u v : V} {z : ℝ} {p : Path}

lemma weight : z ∈ (graph w b).weights u v ↔ (u,z,v) ∈ steps w b := by
  simp only [graph, List.mem_toFinset, List.mem_map, List.mem_filter,
    Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨a, t, c⟩, ⟨ht, hu, hv⟩, he⟩
    subst_vars
    exact ht
  exact fun h => ⟨(u,z,v), ⟨h, rfl, rfl⟩, rfl⟩

def left (w : Params) : V → List Path
  | 0 => [[]]
  | 1 => [[(0, w.c, 1)]]
  | 2 => [[(0, w.c, 1), (1, w.d, 2)]]
  | 3 => [[(0, w.c, 1), (1, w.l, 3)],
            [(0, w.c, 1), (1, w.d, 2), (2, w.l + w.d, 3)]]
  | 4 => [[(0, w.c, 1), (1, w.d, 2), (2, w.l, 4)]]
  | 5 => [[(0, w.c, 1), (1, w.l, 3), (3, w.x, 5)],
            [(0, w.c, 1), (1, w.d, 2), (2, w.l + w.d, 3), (3, w.x, 5)],
            [(0, w.c, 1), (1, w.d, 2), (2, w.l, 4), (4, w.x, 5)]]
  | 6 => [[(0, w.c, 1), (1, w.l, 3), (3, w.y, 6)],
            [(0, w.c, 1), (1, w.d, 2), (2, w.l + w.d, 3), (3, w.y, 6)],
            [(0, w.c, 1), (1, w.d, 2), (2, w.l, 4), (4, w.y, 6)]]

def right (w : Params) : V → List Path
  | 0 => [[]]
  | 1 => [[(0, w.c, 1)],
            [(0, w.c + w.d, 1)]]
  | 2 => []
  | 3 => [[(0, w.c, 1), (1, w.l, 3)],
            [(0, w.c + w.d, 1), (1, w.l, 3)]]
  | 4 => [[(0, w.c, 1), (1, w.l + w.d, 4)],
            [(0, w.c + w.d, 1), (1, w.l + w.d, 4)]]
  | 5 => [[(0, w.c, 1), (1, w.l, 3), (3, w.x, 5)],
            [(0, w.c + w.d, 1), (1, w.l, 3), (3, w.x, 5)],
            [(0, w.c, 1), (1, w.l + w.d, 4), (4, w.x, 5)],
            [(0, w.c + w.d, 1), (1, w.l + w.d, 4), (4, w.x, 5)]]
  | 6 => [[(0, w.c, 1), (1, w.l, 3), (3, w.y, 6)],
            [(0, w.c + w.d, 1), (1, w.l, 3), (3, w.y, 6)],
            [(0, w.c, 1), (1, w.l + w.d, 4), (4, w.y, 6)],
            [(0, w.c + w.d, 1), (1, w.l + w.d, 4), (4, w.y, 6)]]

def routes (w : Params) (b : Bool) (v : V) := if b then right w v else left w v

lemma along (h : p ∈ routes w b v) : follows (graph w b) 0 v p := by
  cases b <;> fin_cases v <;> simp [routes, left, right] at h
  all_goals repeat' cases_type Or
  all_goals subst_vars
  all_goals simp [weight, steps]


lemma extend (h : p ∈ routes w b u) (e : (u,z,v) ∈ steps w b) :
    p ++ [(u,z,v)] ∈ routes w b v := by
  cases b <;> simp [steps] at e
  all_goals repeat' cases_type Or And
  all_goals subst_vars
  all_goals simp [routes, left, right] at h
  all_goals repeat' cases_type Or
  all_goals subst_vars
  all_goals simp [routes, left, right]

lemma exhaustive (h : follows (graph w b) 0 v p) : p ∈ routes w b v := by
  induction p using List.reverseRecOn generalizing v with
  | nil =>
    have : 0 = v := nilPath.mp h
    subst v
    cases b <;> simp [routes, left, right]
  | append_singleton p e ih =>
    obtain ⟨a,l,c⟩ := e
    obtain ⟨j,hj,hc⟩ := splitPath h
    obtain ⟨rfl, hstep, heq⟩ := consPath.mp hc
    have := nilPath.mp heq
    subst v
    exact extend (ih hj) (weight.mp hstep)

lemma permitted : arc (graph w b) u v ↔ (u,v) ∈ (steps w b).map
    (fun e => (e.1,e.2.2)) := by
  rw [List.mem_map]
  constructor
  · rintro ⟨l,hl⟩
    exact ⟨(u,l,v), weight.mp hl, rfl⟩
  · rintro ⟨⟨i,l,j⟩,he,hij⟩
    change (i,j) = (u,v) at hij
    cases hij
    exact ⟨l, weight.mpr he⟩

lemma increasing (h : arc (graph w b) u v) : u < v := by
  rw [permitted] at h
  cases b <;> simp [steps] at h
  all_goals repeat' cases_type Or And
  all_goals subst_vars
  all_goals decide

end NelpPairs.Mixed
