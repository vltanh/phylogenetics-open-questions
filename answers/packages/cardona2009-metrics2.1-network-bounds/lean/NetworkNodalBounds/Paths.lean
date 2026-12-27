module

public import NetworkNodalBounds.Model

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace NetworkNodalBoundsChallenge

variable {n : ℕ} {N : Network n}

def Network.Valid (G : Network n) : Prop :=
  (∀ v, G.Reaches G.root v) ∧ ∀ v p, G.IsPath v v p → p.length = 1

def Network.dominates (G : Network n) (u v : G.Vertex) : Prop :=
  ∀ p, G.IsPath G.root v p → u ∈ p

theorem Network.IsTCTC.valid (h : N.IsTCTC) : N.Valid :=
  ⟨h.2.1,h.2.2.1⟩

theorem chain_iff (p : List N.Vertex) :
    p.IsChain (fun a b => N.arc a b = true) ↔
      ∀ e ∈ p.zip (p.drop 1), N.arc e.1 e.2 = true := by
  induction p with
  | nil => simp
  | cons a p ih =>
    cases p with
    | nil => simp
    | cons b p =>
      rw [List.isChain_cons_cons,ih]
      change _ ↔ ∀ e ∈ (a,b)::_, _
      simp only [List.mem_cons, forall_eq_or_imp]
      rfl

theorem Network.IsPath.chain {a b : N.Vertex} {p : List N.Vertex} (h : N.IsPath a b p) :
    p.IsChain (fun x y => N.arc x y = true) :=
  (chain_iff p).mpr h.2.2

theorem path_join {a b c : N.Vertex} {p q : List N.Vertex}
    (hp : N.IsPath a b p) (hq : N.IsPath b c q) :
    ∃ r, N.IsPath a c r ∧ r.length + 1 = p.length + q.length ∧
      ∀ v, v ∈ r ↔ v ∈ p ∨ v ∈ q := by
  obtain ⟨pre, rfl⟩ := List.getLast?_eq_some_iff.mp hp.2.1
  obtain ⟨post, rfl⟩ := List.head?_eq_some_iff.mp hq.1
  refine ⟨pre ++ b :: post, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simpa only [List.head?_append, List.head?_cons] using hp.1
  · rw [List.getLast?_append, hq.2.1]
    rfl
  · have hpre := List.isChain_append.mp hp.chain
    apply (chain_iff _).mp
    exact hpre.1.append hq.chain (by simpa only [List.head?_cons] using hpre.2.2)
  · simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · intro v
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    tauto

theorem path_split {a v b : N.Vertex} {p : List N.Vertex}
    (hp : N.IsPath a b p) (hv : v ∈ p) :
    ∃ pre post, p = pre ++ v :: post ∧ N.IsPath a v (pre ++ [v]) ∧
      N.IsPath v b (v :: post) := by
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hv
  have hc := List.isChain_append.mp hp.chain
  refine ⟨pre, post, rfl, ⟨?_, ?_, ?_⟩, ⟨rfl, ?_, (chain_iff _).mp hc.2.1⟩⟩
  · simpa only [List.head?_append, List.head?_cons] using hp.1
  · simp
  · apply (chain_iff _).mp
    exact hc.1.append (by simp) (by simpa only [List.head?_cons] using hc.2.2)
  · cases h : (v :: post).getLast? with
    | none => simp at h
    | some b' => simpa only [List.getLast?_append, h, Option.some_or] using hp.2.1

theorem reaches_self (v : N.Vertex) : N.Reaches v v :=
  ⟨[v], rfl, rfl, by simp⟩

theorem reaches_trans {u v w : N.Vertex} (hu : N.Reaches u v) (hv : N.Reaches v w) :
    N.Reaches u w := by
  obtain ⟨p, hp⟩ := hu
  obtain ⟨q, hq⟩ := hv
  obtain ⟨r, hr, _⟩ := path_join hp hq
  exact ⟨r, hr⟩

theorem reaches_antisymm (hN : N.Valid) {u v : N.Vertex}
    (hu : N.Reaches u v) (hv : N.Reaches v u) : u = v := by
  by_contra hn
  obtain ⟨p, hp⟩ := hu
  obtain ⟨q, hq⟩ := hv
  obtain ⟨r, hr, hlen, _⟩ := path_join hp hq
  have hp' : 1 < p.length := by
    cases p with
    | nil => have he := hp.1; simp at he
    | cons a p =>
      cases p with
      | nil => exact (hn (by simpa using hp.1.symm.trans hp.2.1)).elim
      | cons b p => simp
  have hq' : 0 < q.length := by
    cases q with
    | nil => have he := hq.1; simp at he
    | cons => simp
  have := hN.2 u r hr
  omega

theorem dominates_self (v : N.Vertex) : N.dominates v v := by
  intro p hp
  obtain ⟨pre, rfl⟩ := List.getLast?_eq_some_iff.mp hp.2.1
  simp

theorem dominates_root (v : N.Vertex) : N.dominates N.root v := by
  intro p hp
  obtain ⟨post, rfl⟩ := List.head?_eq_some_iff.mp hp.1
  simp

theorem dominates_reaches (hN : N.Valid) {u v : N.Vertex} (hd : N.dominates u v) :
    N.Reaches u v := by
  obtain ⟨p, hp⟩ := hN.1 v
  obtain ⟨_, suffix, _, _, hs⟩ := path_split hp (hd p hp)
  exact ⟨_, hs⟩

theorem dominates_trans {u v w : N.Vertex} (hu : N.dominates u v) (hv : N.dominates v w) :
    N.dominates u w := by
  intro p hp
  obtain ⟨pre, post, he, hs, _⟩ := path_split hp (hv p hp)
  rw [he]
  simpa only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] using
    Or.imp_right (fun h => Or.inl h) (List.mem_append.mp (hu _ hs))

theorem comparable_from_dominated_descendant (hN : N.Valid) {u v w : N.Vertex}
    (hu : N.Reaches u w) (hv : N.dominates v w) : N.Reaches u v ∨ N.Reaches v u := by
  obtain ⟨p, hp⟩ := hN.1 u
  obtain ⟨q, hq⟩ := hu
  obtain ⟨r, hr, _, hm⟩ := path_join hp hq
  rcases (hm v).mp (hv r hr) with hh | hh
  · obtain ⟨_, _, _, _, hs⟩ := path_split hp hh
    exact Or.inr ⟨_, hs⟩
  · obtain ⟨_, _, _, hs, _⟩ := path_split hq hh
    exact Or.inl ⟨_, hs⟩

theorem dominates_of_reaches_common_descendant (hN : N.Valid) {u v w : N.Vertex}
    (huv : N.Reaches u v) (hvw : N.Reaches v w) (huw : N.dominates u w) :
    N.dominates u v := by
  intro p hp
  obtain ⟨q, hq⟩ := hvw
  obtain ⟨r, hr, _, hm⟩ := path_join hp hq
  rcases (hm u).mp (huw r hr) with h | h
  · exact h
  · obtain ⟨_, _, _, he, _⟩ := path_split hq h
    have eq := reaches_antisymm hN huv ⟨_, he⟩
    exact eq ▸ dominates_self v p hp

theorem edge_reaches {u v : N.Vertex} (h : N.arc u v = true) : N.Reaches u v :=
  ⟨[u,v],rfl,rfl,by simp [h]⟩

theorem first_edge {u v : N.Vertex} {p : List N.Vertex} (h : N.IsPath u v p) :
    (u = v ∧ p.length = 1) ∨ ∃ a, N.arc u a = true ∧ N.Reaches a v := by
  obtain ⟨post, rfl⟩ := List.head?_eq_some_iff.mp h.1
  cases post with
  | nil => exact Or.inl ⟨Option.some.inj h.2.1, rfl⟩
  | cons a post =>
    have hc := List.isChain_cons_cons.mp h.chain
    exact Or.inr ⟨a,hc.1,a :: post,rfl,by simpa using h.2.1,(chain_iff _).mp hc.2⟩

theorem last_edge {u v : N.Vertex} {p : List N.Vertex} (h : N.IsPath u v p) :
    (u = v ∧ p.length = 1) ∨ ∃ a q, N.arc a v = true ∧ N.IsPath u a q ∧ p = q ++ [v] := by
  obtain ⟨pre, rfl⟩ := List.getLast?_eq_some_iff.mp h.2.1
  cases he : pre.getLast? with
  | none =>
    have h0 : pre = [] := by simpa using he
    subst pre
    exact Or.inl ⟨Option.some.inj h.1.symm,rfl⟩
  | some a =>
    have hc := List.isChain_append.mp h.chain
    refine Or.inr ⟨a, pre, ?_, ⟨?_, he, (chain_iff _).mp hc.1⟩, rfl⟩
    · exact hc.2.2 a he v rfl
    · cases pre with
      | nil => simp at he
      | cons x t => exact h.1

theorem dominates_back {u v a : N.Vertex} (hu : N.dominates u v)
    (ha : N.arc a v = true) (hne : u ≠ v) : N.dominates u a := by
  intro p hp
  obtain ⟨r,hr,_,hm⟩ := path_join hp (show N.IsPath a v [a,v] from
    ⟨rfl,rfl,by simp [ha]⟩)
  rcases (hm u).mp (hu r hr) with h | h
  · exact h
  · have he : u = a := by simpa [hne] using h
    rw [he]
    exact dominates_self _ _ hp

theorem dominates_step {u v : N.Vertex} (hne : v ≠ N.root)
    (parents : ∀ a, N.arc a v = true → N.dominates u a) : N.dominates u v := by
  intro p hp
  rcases last_edge hp with h | ⟨a,q,ha,hq,rfl⟩
  · exact (hne h.1.symm).elim
  · exact List.mem_append.mpr (Or.inl (parents a ha q hq))

theorem no_loop (hN : N.Valid) {v : N.Vertex} : N.arc v v ≠ true :=
  fun h => by have := hN.2 v [v,v] ⟨rfl,rfl,by simp [h]⟩; simp at this

end NetworkNodalBoundsChallenge
