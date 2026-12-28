module
public import SPRScoring.Cut
@[expose] public noncomputable section
namespace SPRScoring
open scoped Classical
open Finset SimpleGraph

variable {P B : Type} {H : SimpleGraph P} {G : SimpleGraph B}
variable {s x y : P} {u v j k : B}

def middle (P B : Type) : Vertex P B := .inr none

theorem left_adj : (graft H G s u v).Adj (leftV x) (leftV y) ↔ H.Adj x y := by
  simp only [graft,fromRel_adj,leftV,ne_eq,Sum.inl.injEq]
  constructor
  · rintro ⟨_,h|h⟩
    · exact h
    exact Adj.symm h
  exact fun h => ⟨h.ne,Or.inl h⟩

theorem right_adj : (graft H G s u v).Adj (rightV j) (rightV k) ↔
    G.Adj j k ∧ ¬hit u v j k := by
  simp only [graft,fromRel_adj,rightV,ne_eq,Sum.inr.injEq,Option.some.injEq,hit]
  constructor
  · rintro ⟨_,h|h⟩
    · exact h
    exact ⟨h.1.symm,by have := h.2;tauto⟩
  exact fun h => ⟨h.1.ne,Or.inl h⟩

theorem middle_left : (graft H G s u v).Adj (middle P B) (leftV s) := by
  simp [middle,graft,fromRel_adj,leftV]

theorem middle_right {a : B} (ha : a = u ∨ a = v) :
    (graft H G s u v).Adj (middle P B) (rightV a) := by
  simpa [middle,graft,fromRel_adj,rightV] using ha

theorem lift_left (h : H.Connected) (G : SimpleGraph B) (s x y : P) (u v : B) :
    ∃ p : (graft H G s u v).Walk (leftV x) (leftV y), p.length = H.dist x y := by
  obtain ⟨p,d⟩ := h.exists_walk_length_eq_dist x y
  rw [← d]
  clear d
  induction p with
  | nil => exact ⟨.nil,rfl⟩
  | cons a p ih =>
    obtain ⟨w,k⟩ := ih
    exact ⟨.cons (left_adj.mpr a) w,by simp [k]⟩

theorem lift_right (h : G.Connected) (he : G.Adj u v) (H : SimpleGraph P) (s : P)
    (e : ¬crosses G u v j k) :
    ∃ p : (graft H G s u v).Walk (rightV j) (rightV k), p.length = G.dist j k := by
  obtain ⟨p,d⟩ := h.exists_walk_length_eq_dist j k
  obtain ⟨w,k⟩ := avoid_walk h he (graft H G s u v) rightV
    (fun g z => right_adj.mpr ⟨g,z⟩) p d e
  exact ⟨w,k.trans d⟩

theorem lift_middle (h : G.Connected) (he : G.Adj u v) (H : SimpleGraph P) (s : P)
    (j : B) :
    ∃ p : (graft H G s u v).Walk (middle P B) (rightV j), p.length = hdist G u v j := by
  unfold hdist
  rcases le_total (G.dist u j) (G.dist v j) with l|l
  · obtain ⟨p,d⟩ := lift_right h he H s (j := u) (k := j) (by
      rw [cross_iff];unfold through;omega)
    exact ⟨.cons (middle_right (Or.inl rfl)) p,by rw [Walk.length_cons];omega⟩
  obtain ⟨p,d⟩ := lift_right h he H s (j := v) (k := j) (by
    rw [cross_iff];unfold through;omega)
  exact ⟨.cons (middle_right (Or.inr rfl)) p,by rw [Walk.length_cons];omega⟩

theorem lift_cross (h : G.Connected) (he : G.Adj u v) (H : SimpleGraph P) (s : P)
    (j k : B) :
    ∃ p : (graft H G s u v).Walk (rightV j) (rightV k),
      p.length = G.dist j k + (if crosses G u v j k then 1 else 0) := by
  split
  · rename_i e
    obtain ⟨p,i⟩ := lift_middle h he H s j
    obtain ⟨q,r⟩ := lift_middle h he H s k
    refine ⟨p.reverse.append q,?_⟩
    rw [Walk.length_append,Walk.length_reverse,i,r]
    unfold hdist
    rw [dist_comm (u := u) (v := j),dist_comm (u := v) (v := j)]
    have l : G.dist j k ≤ G.dist j u + G.dist u k := h.dist_triangle
    have m : G.dist j k ≤ G.dist j v + G.dist v k := h.dist_triangle
    rw [cross_iff] at e
    unfold through at e
    omega
  rename_i e
  simp only [Nat.add_zero]
  exact lift_right h he H s e

end SPRScoring
