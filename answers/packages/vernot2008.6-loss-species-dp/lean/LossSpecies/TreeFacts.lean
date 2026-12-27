import LossSpecies.Defs

set_option autoImplicit false

namespace LossSpecies

open Finset Relation

variable {T : Tree}

theorem desc_member {v : Fin T.size} {a : ℕ} :
    a ∈ desc T v ↔ ∃ x : Fin T.size, Anc T v x ∧ T.label x = some a := by
  classical
  simp [desc, Option.mem_toFinset]

theorem desc_mono {u v : Fin T.size} (h : Anc T u v) : desc T v ⊆ desc T u := by
  intro a ha
  obtain ⟨x, hx, label⟩ := desc_member.mp ha
  exact desc_member.mpr ⟨x, h.trans hx, label⟩

theorem anc_or_strict {u v : Fin T.size} (h : Anc T u v) : v = u ∨ StrictAnc T u v :=
  reflTransGen_iff_eq_or_transGen.mp h

theorem no_reverse (shape : Shape T) {u v : Fin T.size} (h : StrictAnc T u v) : ¬ Anc T v u := by
  intro back
  rcases anc_or_strict back with hEq | hStrict
  · exact (shape.1 u).2 (hEq ▸ h)
  · exact (shape.1 u).2 (h.trans hStrict)

theorem strict_edge {u v : Fin T.size} (h : Edge T u v) : StrictAnc T u v := TransGen.single h

theorem strict_anc {u v : Fin T.size} (h : StrictAnc T u v) : Anc T u v := reflTransGen_iff_eq_or_transGen.mpr (Or.inr h)

theorem common_ancestors (shape : Shape T) {a b x : Fin T.size}
    (ax : Anc T a x) (bx : Anc T b x) : Anc T a b ∨ Anc T b a := by
  have unique : Relator.RightUnique (Function.swap (Edge T)) := fun _ _ _ h k => shape.2.2.1 _ _ _ h k
  have left := (reflTransGen_swap).mpr ax
  have right := (reflTransGen_swap).mpr bx
  rcases ReflTransGen.total_of_right_unique unique left right with h | h
  · exact Or.inr (reflTransGen_swap.mp h)
  · exact Or.inl (reflTransGen_swap.mp h)

theorem different_siblings (shape : Shape T) {u a b : Fin T.size}
    (ha : Edge T u a) (hb : Edge T u b) (ne : a ≠ b) : ¬ Anc T a b := by
  intro h
  rcases ReflTransGen.cases_tail h with eq | ⟨x, hx, pred⟩
  · exact ne eq.symm
  · have e := shape.2.2.1 x u b pred hb
    exact no_reverse shape (strict_edge ha) (e ▸ hx)

theorem descendant_label (shape : Shape T) (v : Fin T.size) : (desc T v).Nonempty := by
  classical
  let ancestor : LE (Fin T.size) := ⟨Anc T⟩
  let ancestorTrans : IsTrans (Fin T.size) (Anc T) := ⟨fun _ _ _ => ReflTransGen.trans⟩
  let reached : Set (Fin T.size) := {u | Anc T v u}
  obtain ⟨x, hx⟩ := @Set.Finite.exists_maximal _ ancestor ancestorTrans reached (Set.toFinite reached) ⟨v, ReflTransGen.refl⟩
  have leaf : T.child x = ∅ := by
    apply Finset.not_nonempty_iff_eq_empty.mp
    rintro ⟨c, hc⟩
    exact no_reverse shape (strict_edge hc) (hx.2 (hx.1.tail hc) (strict_anc (strict_edge hc)))
  obtain ⟨a, ha⟩ := shape.2.2.2.2 x leaf
  exact ⟨a, desc_member.mpr ⟨x, hx.1, ha⟩⟩

theorem covered_by_child (shape : Shape T) {u : Fin T.size} (internal : (T.child u).Nonempty)
    {a : ℕ} (ha : a ∈ desc T u) : ∃ c ∈ T.child u, a ∈ desc T c := by
  obtain ⟨x, reach, hlabel⟩ := desc_member.mp ha
  rcases ReflTransGen.cases_head reach with h | ⟨c, hc, cx⟩
  · exact False.elim (by rw [← h, (shape.2.2.2.1 u internal).2] at hlabel; contradiction)
  · exact ⟨c, hc, desc_member.mpr ⟨x, cx, hlabel⟩⟩

theorem disjoint_child_desc {X : Taxa} (species : SpeciesOn T X) {u a b : Fin T.size}
    (ha : Edge T u a) (hb : Edge T u b) (ne : a ≠ b) : Disjoint (desc T a) (desc T b) := by
  rw [Finset.disjoint_left]
  intro t hat hbt
  obtain ⟨x, hx, labelX⟩ := desc_member.mp hat
  obtain ⟨y, hy, labelY⟩ := desc_member.mp hbt
  rw [← species.2.2 x y t labelX labelY] at hy
  rcases common_ancestors species.1 hx hy with h | h
  · exact different_siblings species.1 ha hb ne h
  · exact different_siblings species.1 hb ha ne.symm h

theorem cover_comparable {X D : Taxa} (species : SpeciesOn T X) (nonempty : D.Nonempty)
    {a b : Fin T.size} (ha : D ⊆ desc T a) (hb : D ⊆ desc T b) : Anc T a b ∨ Anc T b a := by
  obtain ⟨x, hx⟩ := nonempty
  obtain ⟨u, hu, labU⟩ := desc_member.mp (ha hx)
  obtain ⟨v, hv, labV⟩ := desc_member.mp (hb hx)
  rw [← species.2.2 u v x labU labV] at hv
  exact common_ancestors species.1 hu hv

theorem maps_exists (shape : Shape T) {D : Taxa} (root : D ⊆ desc T T.root) :
    ∃ v : Fin T.size, Maps T D v := by
  classical
  let ancestor : LE (Fin T.size) := ⟨Anc T⟩
  let ancestorTrans : IsTrans (Fin T.size) (Anc T) := ⟨fun _ _ _ => ReflTransGen.trans⟩
  let covered : Set (Fin T.size) := {v | D ⊆ desc T v}
  obtain ⟨v, hv⟩ := @Set.Finite.exists_maximal _ ancestor ancestorTrans covered (Set.toFinite covered) ⟨T.root, root⟩
  exact ⟨v, hv.1, fun c hc h => no_reverse shape (strict_edge hc) (hv.2 h (strict_anc (strict_edge hc)))⟩

theorem maps_lowest {X D : Taxa} (species : SpeciesOn T X) (nonempty : D.Nonempty)
    {a b : Fin T.size} (covers : D ⊆ desc T a) (maps : Maps T D b) : Anc T a b := by
  rcases cover_comparable species nonempty covers maps.1 with h | h
  · exact h
  · rcases ReflTransGen.cases_head h with eq | ⟨c, hc, rest⟩
    · exact eq ▸ ReflTransGen.refl
    · exact False.elim (maps.2 c hc (covers.trans (desc_mono rest)))

end LossSpecies
