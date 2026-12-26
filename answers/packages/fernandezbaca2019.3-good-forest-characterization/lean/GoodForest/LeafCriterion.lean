import GoodForest.Defs

namespace GoodForest
open SimpleGraph

variable {V : Type*} {G T : SimpleGraph V} {L : Set V}

theorem leaf_neighbor_subsingleton {v : V} (hv : Leaf T v) :
    (T.neighborSet v).Subsingleton := by
  obtain ⟨a, ha, hua⟩ := hv
  intro x hx y hy
  exact (hua x hx).trans (hua y hy).symm

theorem leaves_removed_connected (hT : T.Connected) (hL : ∀ v ∈ L, Leaf T v)
    (hne : Lᶜ.Nonempty) : (T.induce Lᶜ).Connected := by
  letI : Nonempty ↑Lᶜ := hne.to_subtype
  refine ⟨hT.preconnected.induce_of_degree_eq_one ?_⟩
  intro v hv
  exact leaf_neighbor_subsingleton (hL v (by simpa using hv))

theorem leafCapable_implies_core (h : leafCapable G L) (hne : Lᶜ.Nonempty) :
    (G.induce Lᶜ).Connected := by
  obtain ⟨T, ⟨hle, hT⟩, hL⟩ := h
  apply (leaves_removed_connected hT.connected hL hne).mono
  intro x y hxy
  exact hle hxy

theorem attached_connected (a : V → V)
    (hcore : (G.induce Lᶜ).Connected)
    (ha : ∀ x ∈ L, G.Adj x (a x) ∧ a x ∉ L) :
    (attached G L a).Connected := by
  classical
  obtain ⟨⟨r, hr⟩⟩ := hcore.nonempty
  let f : G.induce Lᶜ →g attached G L a :=
    { toFun := Subtype.val
      map_rel' := by
        intro x y hxy
        exact ⟨hxy, fun hx => False.elim (x.property hx),
          fun hy => False.elim (y.property hy)⟩ }
  have reach : ∀ x, (attached G L a).Reachable x r := by
    intro x
    by_cases hx : x ∈ L
    · have he : (attached G L a).Adj x (a x) :=
        ⟨(ha x hx).1, fun _ => rfl, fun hy => False.elim ((ha x hx).2 hy)⟩
      exact he.reachable.trans ((hcore ⟨a x, (ha x hx).2⟩ ⟨r, hr⟩).map f)
    · exact (hcore ⟨x, hx⟩ ⟨r, hr⟩).map f
  letI : Nonempty V := ⟨r⟩
  exact ⟨fun x y => (reach x).trans (reach y).symm⟩

theorem chosen_attachments_give_leaf_tree (a : V → V)
    (hcore : (G.induce Lᶜ).Connected)
    (ha : ∀ x ∈ L, G.Adj x (a x) ∧ a x ∉ L) :
    leafCapable G L := by
  obtain ⟨T, hTH, hT⟩ := (attached_connected a hcore ha).exists_isTree_le
  refine ⟨T, ⟨fun _ _ hxy => (hTH hxy).1, hT⟩, ?_⟩
  intro x hx
  have hne : x ≠ a x := by
    intro he
    exact (ha x hx).2 (he ▸ hx)
  obtain ⟨y, hy⟩ := (hT.preconnected x (a x)).nonempty_neighborSet_left hne
  refine ⟨y, hy, ?_⟩
  intro z hz
  exact ((hTH hz).2.1 hx).trans ((hTH hy).2.1 hx).symm

/-- The equivalence uses actual SimpleGraph spanning trees. -/
theorem leaf_criterion (hG : G.Connected) (hi : Independent G L)
    (hne : Lᶜ.Nonempty) :
    leafCapable G L ↔ (G.induce Lᶜ).Connected := by
  classical
  refine ⟨fun h => leafCapable_implies_core h hne, ?_⟩
  intro hc
  obtain ⟨r, hr⟩ := hne
  have hn : ∀ x ∈ L, ∃ y, G.Adj x y ∧ y ∉ L := by
    intro x hx
    have hxr : x ≠ r := by intro he; exact hr (he ▸ hx)
    obtain ⟨y, hxy⟩ := (hG x r).nonempty_neighborSet_left hxr
    exact ⟨y, hxy, fun hy => hi hx hy hxy⟩
  let a : V → V := fun x => if hx : x ∈ L then (hn x hx).choose else r
  apply chosen_attachments_give_leaf_tree a hc
  intro x hx
  simpa [a, hx] using (hn x hx).choose_spec

end GoodForest
