module

public import NetworkNodalBounds.Graph

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace NetworkNodalBoundsChallenge

attribute [local instance] Network.verticesFinite
variable {n : ℕ} {N M : Network n} {u v w : N.Vertex} {i j : Fin n}
open Network

def thread (N : Network n) (f : N.Vertex → N.Vertex) (x y : N.Vertex) :=
  N.arc x y = true ∧ f x = y

def follows (N : Network n) (f : N.Vertex → N.Vertex) :=
  Relation.ReflTransGen (thread N f)

structure Wires (N : Network n) where
  valid : N.IsTCTC
  time : N.Vertex → ℕ
  clock : ∀ u v, N.arc u v = true →
    (N.IsTreeVertex v → time u < time v) ∧ (¬ N.IsTreeVertex v → time u = time v)
  pick : N.Vertex → N.Vertex
  child : ∀ u, 0 < N.outDegree u → N.arc u (pick u) = true ∧ N.IsTreeVertex (pick u)
  owner : N.Vertex → Fin n
  run : ∀ u, follows N pick u (N.label (owner u))

theorem wiring (h : N.IsTCTC) : Nonempty (Wires N) := by
  obtain ⟨t,ht⟩ := h.2.2.2.2.2.2.2.2
  have hx : ∀ u, ∃ v, 0 < N.outDegree u → N.arc u v = true ∧ N.IsTreeVertex v := by
    intro u
    by_cases hu : 0 < N.outDegree u
    · obtain ⟨v,hv⟩ := h.2.2.2.2.2.2.2.1 u hu
      exact ⟨v,fun _ => hv⟩
    exact ⟨u,fun h => (hu h).elim⟩
  choose f hf using hx
  have hh (u) : ∃ i, follows N f u (N.label i) := by
    induction u using WellFounded.induction
      (measure (fun u => Fintype.card N.Vertex - (N.before u).card)).wf with
    | h u ih =>
      rcases Nat.eq_zero_or_pos (N.outDegree u) with hu|hu
      · obtain ⟨i,rfl⟩ := (h.2.2.2.2.1 u).mp hu
        exact ⟨i,.refl⟩
      have he := (hf _ hu).1
      have lt : Fintype.card N.Vertex - (N.before (f u)).card <
          Fintype.card N.Vertex - (N.before u).card := by
        have := edge_lt h.valid he
        have := card_le_univ (N.before (f u))
        omega
      obtain ⟨i,hi⟩ := ih _ lt
      exact ⟨i,Relation.ReflTransGen.head ⟨he,rfl⟩ hi⟩
  choose l hl using hh
  exact ⟨h,t,ht,f,hf,l,hl⟩

namespace Wires

variable (a : Wires N)

theorem strict {a : Wires N} (h : thread N a.pick u v) : a.time u < a.time v := by
  exact (a.clock _ _ h.1).1 (h.2 ▸ (a.child _ (pos_out h.1)).2)

theorem terminal_unique (h : follows N a.pick u (N.label i))
    (g : follows N a.pick u (N.label j)) : i = j := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    rcases g.cases_head with e|⟨x,hx,_⟩
    · exact a.valid.2.2.2.1 e
    exact ((pos_out hx.1).ne' (leaf_out a.valid _)).elim
  | @head x y h _ ih =>
    rcases g.cases_head with e|⟨z,hz,hzz⟩
    · exact ((pos_out h.1).ne' (e.symm ▸ leaf_out a.valid j)).elim
    exact ih (h.2.symm.trans hz.2 ▸ hzz)

theorem label (i : Fin n) : a.owner (N.label i) = i :=
  a.terminal_unique (a.run _) .refl

theorem selected (h : thread N a.pick u v) : a.owner u = a.owner v :=
  a.terminal_unique (a.run _) (Relation.ReflTransGen.head h (a.run _))

theorem comparable (h : follows N a.pick u w) (g : follows N a.pick v w) :
    follows N a.pick u v ∨ follows N a.pick v u := by
  induction h with
  | refl => exact Or.inr g
  | @tail x y h ha ih =>
    rcases g.cases_tail with e|⟨z,hz,hza⟩
    · exact Or.inl (e ▸ Relation.ReflTransGen.tail h ha)
    have he := unique_in (ha.2 ▸ (a.child _ (pos_out ha.1)).2) ha.1 hza.1
    exact ih (he ▸ hz)

theorem same_line (e : a.owner u = a.owner v) :
    follows N a.pick u v ∨ follows N a.pick v u :=
  a.comparable (a.run _) (by rw [e];exact a.run _)

theorem line_time (h : follows N a.pick u v) : a.time u ≤ a.time v := by
  induction h with
  | refl => exact le_rfl
  | tail _ g ih => exact ih.trans (strict g).le

theorem time_ne (h : follows N a.pick u v) (hne : u ≠ v) : a.time u < a.time v := by
  obtain ⟨_,hf,hh⟩ := h.cases_head.resolve_left hne
  exact (strict hf).trans_le (a.line_time hh)

theorem line_eq (hl : a.owner u = a.owner v) (ht : a.time u = a.time v) : u = v := by
  by_contra he
  rcases a.same_line hl with h|h
  · exact (a.time_ne h he).ne ht
  exact (a.time_ne h (Ne.symm he)).ne ht.symm

theorem step_iff (h : N.arc u v = true) : a.owner u = a.owner v ↔ a.pick u = v := by
  refine ⟨fun he => ?_,fun he => a.selected ⟨h,he⟩⟩
  have ht : a.time u ≤ a.time v := by
    by_cases hd : N.IsTreeVertex v
    · exact ((a.clock _ _ h).1 hd).le
    exact ((a.clock _ _ h).2 hd).le
  have hn : u ≠ v := fun e => no_loop a.valid.valid (e ▸ h)
  obtain h' := (a.same_line he).resolve_right (fun h => ht.not_gt (a.time_ne h (Ne.symm hn)))
  obtain ⟨x,_,hx⟩ := h'.cases_tail.resolve_left (Ne.symm hn)
  exact (unique_in (hx.2 ▸ (a.child _ (pos_out hx.1)).2) hx.1 h) ▸ hx.2

end Wires

end NetworkNodalBoundsChallenge
