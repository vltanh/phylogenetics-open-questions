module

public import TripartitionTopology.Model

@[expose] public section

open scoped Classical

namespace TripartitionTopology

variable {n : ℕ} {N : Network n}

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
  · have hpre := List.isChain_append.mp hp.2.2
    exact hpre.1.append hq.2.2 (by simpa only [List.head?_cons] using hpre.2.2)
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
  have hc := List.isChain_append.mp hp.2.2
  refine ⟨pre, post, rfl, ⟨?_, ?_, ?_⟩, ⟨rfl, ?_, hc.2.1⟩⟩
  · simpa only [List.head?_append, List.head?_cons] using hp.1
  · simp
  · exact hc.1.append (by simp) (by simpa only [List.head?_cons] using hc.2.2)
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
  have := hN.2.1 u r hr
  omega

theorem dominates_self (v : N.Vertex) : N.Dominates v v := by
  intro p hp
  obtain ⟨pre, rfl⟩ := List.getLast?_eq_some_iff.mp hp.2.1
  simp

theorem dominates_root (v : N.Vertex) : N.Dominates N.root v := by
  intro p hp
  obtain ⟨post, rfl⟩ := List.head?_eq_some_iff.mp hp.1
  simp

theorem dominates_reaches (hN : N.Valid) {u v : N.Vertex} (hd : N.Dominates u v) :
    N.Reaches u v := by
  obtain ⟨p, hp⟩ := hN.1 v
  obtain ⟨_, suffix, _, _, hs⟩ := path_split hp (hd p hp)
  exact ⟨_, hs⟩

theorem dominates_trans {u v w : N.Vertex} (hu : N.Dominates u v) (hv : N.Dominates v w) :
    N.Dominates u w := by
  intro p hp
  obtain ⟨pre, post, he, hs, _⟩ := path_split hp (hv p hp)
  rw [he]
  simpa only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] using
    Or.imp_right (fun h => Or.inl h) (List.mem_append.mp (hu _ hs))

theorem comparable_from_dominated_descendant (hN : N.Valid) {u v w : N.Vertex}
    (hu : N.Reaches u w) (hv : N.Dominates v w) : N.Reaches u v ∨ N.Reaches v u := by
  obtain ⟨p, hp⟩ := hN.1 u
  obtain ⟨q, hq⟩ := hu
  obtain ⟨r, hr, _, hm⟩ := path_join hp hq
  rcases (hm v).mp (hv r hr) with hh | hh
  · obtain ⟨_, _, _, _, hs⟩ := path_split hp hh
    exact Or.inr ⟨_, hs⟩
  · obtain ⟨_, _, _, hs, _⟩ := path_split hq hh
    exact Or.inl ⟨_, hs⟩

theorem dominates_of_reaches_common_descendant (hN : N.Valid) {u v w : N.Vertex}
    (huv : N.Reaches u v) (hvw : N.Reaches v w) (huw : N.Dominates u w) :
    N.Dominates u v := by
  intro p hp
  obtain ⟨q, hq⟩ := hvw
  obtain ⟨r, hr, _, hm⟩ := path_join hp hq
  rcases (hm u).mp (huw r hr) with h | h
  · exact h
  · obtain ⟨_, _, _, he, _⟩ := path_split hq h
    have eq := reaches_antisymm hN huv ⟨_, he⟩
    exact eq ▸ dominates_self v p hp

end TripartitionTopology
