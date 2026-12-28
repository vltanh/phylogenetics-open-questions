import NelpPairs.Atlas

namespace NelpPairs.Mixed

open Trace
noncomputable section

variable {w : Params} {b : Bool} {u v : V}

lemma grows (h : Relation.TransGen (arc (graph w b)) u v) : u < v := by
  induction h with
  | single h => exact increasing h
  | tail _ he ih => exact lt_trans ih (increasing he)

lemma pos {z : ℝ} (h : z ∈ (graph w b).weights u v) : 0 < z := by
  rw [weight] at h
  cases b <;> simp [steps] at h
  all_goals repeat' cases_type Or And
  all_goals subst_vars
  all_goals linarith only [w.hc,w.hl,w.hd,w.hx,w.hy]

lemma labelled (w : Params) (b : Bool) :
    ∀ v, (v ∈ (graph w b).vertices ∧ Sink (graph w b) v) ↔ ∃ i, tips i = v := by
  simp only [Sink, permitted]
  cases b <;> simp [graph, steps] <;> decide

lemma endpoints (w : Params) (b : Bool) :
    ∀ u v, arc (graph w b) u v →
    u ∈ (graph w b).vertices ∧ v ∈ (graph w b).vertices := by
  simp only [permitted]
  cases b <;> simp [graph, steps]
  decide

lemma reachable (w : Params) (b : Bool) (v : V) (h : v ∈ (graph w b).vertices) :
    ∃ p, follows (graph w b) (graph w b).root v p := by
  have : ∃ p, p ∈ routes w b v := by
    cases b <;> fin_cases v <;> simp [graph, routes, left, right] at h ⊢
  obtain ⟨p,hp⟩ := this
  exact ⟨p,along hp⟩

def net (w : Params) (b : Bool) : Network 7 2 where
  graph := graph w b
  labels := tips
  rooted := ⟨by cases b <;> simp [graph],reachable w b⟩
  acyclic u h := (lt_irrefl u) (grows h)
  noIncomingRoot u h := (not_lt_of_ge (Fin.zero_le u)) (increasing h)
  arcEndpoints := endpoints w b
  positive _ _ _ h := pos h
  leaves := labelled w b

theorem canonical (w : Params) (b : Bool) : FunnelFree (net w b) := by
  simp only [FunnelFree, net, permitted]
  intro v
  cases b <;> fin_cases v <;> simp [graph, steps]
  all_goals right
  all_goals first | exact ⟨3,2,by decide⟩ | exact ⟨3,4,by decide⟩ | exact ⟨5,6,by decide⟩

theorem separated (w : Params) : Nelp (net w false) := by
  by_contra h
  obtain ⟨i,p,q,hp,hq,he,hn⟩ := rootClash h
  have a := exhaustive (v := tips i) (w := w) (b := false) hp
  have c := exhaustive (v := tips i) (w := w) (b := false) hq
  fin_cases i <;> simp [tips, routes, left] at a c
  all_goals repeat' cases_type Or
  all_goals subst_vars
  all_goals first | exact hn rfl | simp at he; linarith only [w.hd,he]

theorem collides (w : Params) : ¬ Nelp (net w true) := by
  let p : Path := [(0,w.c,1), (1,w.l+w.d,4), (4,w.x,5)]
  let q : Path := [(0,w.c+w.d,1), (1,w.l,3), (3,w.x,5)]
  have hp : p ∈ routes w true 5 := by simp [routes, right, p]
  have hq : q ∈ routes w true 5 := by simp [routes, right, q]
  intro h
  have e := h 0 5 p q (along hp) (along hq) (by simp [p,q]; ring)
  simp [p,q] at e

end
end NelpPairs.Mixed
