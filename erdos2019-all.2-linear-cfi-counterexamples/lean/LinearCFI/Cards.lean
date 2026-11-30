import LinearCFI.Neighbours

namespace LinearCFI
variable {m : ℕ}

def Survives (x : Label m) (v : Vertex m) : Prop :=
  v ≠ labelVertex x ∧ v ≠ leafParent x

abbrev CardVertex (m : ℕ) (x : Label m) := {v : Vertex m // Survives x v}

/-- Literal leaf removal followed by suppression of its degree-three parent.
The surviving parent-neighbours gain the new edge. A separate theorem proves
that this edge was absent, so no parallel-edge merging is taking place. -/
def CardAdj (c : Block m → Bool) (x : Label m) (u v : CardVertex m x) : Prop :=
  u ≠ v ∧ (Adj c u.1 v.1 ∨ (Adj c u.1 (leafParent x) ∧ Adj c (leafParent x) v.1))

structure CardIso (c d : Block m → Bool) (x : Label m) where
  index : CardVertex m x ≃ CardVertex m x
  adjacency : ∀ u v, CardAdj c x u v ↔ CardAdj d x (index u) (index v)
  labels : ∀ y (hy : Survives x (labelVertex y)),
    index ⟨labelVertex y,hy⟩ = ⟨labelVertex y,hy⟩

def kind (x : Label m) (v : Block m) : Kind :=
  match x with
  | .inl w => if v=w then 3 else 0
  | .inr false => if v=first m then 1 else 0
  | .inr true => if v=last m then 2 else 0

theorem survives_iff (x : Label m) (v : Block m) (s : Fin 10) :
    Survives x (at v s) ↔ s ∉ erasedSlots (kind x v) := by
  cases x with
  | inl w =>
      by_cases h : v=w
      · subst v; simp [Survives,kind,erasedSlots,labelVertex,leafParent,at]
      · simp [Survives,kind,erasedSlots,labelVertex,leafParent,at,h]
  | inr b =>
      cases b
      · by_cases h : v=first m
        · subst v; simp [Survives,kind,erasedSlots,labelVertex,leafParent,at]
        · simp [Survives,kind,erasedSlots,labelVertex,leafParent,at,h]
      · by_cases h : v=last m
        · subst v; simp [Survives,kind,erasedSlots,labelVertex,leafParent,at]
        · simp [Survives,kind,erasedSlots,labelVertex,leafParent,at,h]

theorem kind_nonzero (x : Label m) (v : Block m) :
    kind x v ≠ 0 ↔ v = (leafParent x).1 := by
  cases x with
  | inl w => by_cases h : v=w <;> simp [kind,leafParent,at,h]
  | inr b => cases b
             · by_cases h : v=first m <;> simp [kind,leafParent,at,h]
             · by_cases h : v=last m <;> simp [kind,leafParent,at,h]

theorem kind_parent (x : Label m) (v : Block m) (h : kind x v ≠ 0) :
    leafParent x = at v (parentSlot (kind x v)) := by
  have hv := (kind_nonzero x v).mp h
  cases x with
  | inl w => change v=w at hv; subst v; simp [kind,leafParent,parentSlot,at]
  | inr b => cases b
             · change v=first m at hv; subst v; simp [kind,leafParent,parentSlot,at]
             · change v=last m at hv; subst v; simp [kind,leafParent,parentSlot,at]

theorem kind_geometry (x : Label m) (v : Block m) :
    (kind x v=1 → isLeft v=true) ∧ (kind x v=2 → isRight v=true) := by
  cases x with
  | inl w => by_cases h : v=w <;> simp [kind,h]
  | inr b => cases b
             · by_cases h : v=first m
               · subst v; simp [kind,(first_flags (m := m)).1]
               · simp [kind,h]
             · by_cases h : v=last m
               · subst v; simp [kind,(last_flags (m := m)).2]
               · simp [kind,h]

/-- A parent of a labelled leaf has no connector leading out of its block. -/
theorem parent_same_block (c : Block m → Bool) (x : Label m) (u : Vertex m)
    (h : Adj c (leafParent x) u) : u.1=(leafParent x).1 := by
  cases x with
  | inl v =>
      exact ((local_only c v 8 (by decide) (by decide) (by decide) (by decide) u).mp h).1.symm
  | inr b =>
      cases b
      · rcases h with ⟨he,_⟩ | h | h
        · exact he.symm
        · simp [leafParent,at,Connector] at h
        · have hh := h.1
          simp [leafParent,at,first] at hh
      · rcases h with ⟨he,_⟩ | h | h
        · exact he.symm
        · have hh := h.1
          have hu := u.1.isLt
          simp [leafParent,at,last] at hh
          omega
        · simp [leafParent,at,Connector] at h

theorem no_parent_in_other_block (c : Block m → Bool) (x : Label m)
    (v : Block m) (hk : kind x v=0) (s : Fin 10) :
    ¬ Adj c (at v s) (leafParent x) := by
  intro h
  have he := parent_same_block c x (at v s) (adj_symm c h)
  have hn := (kind_nonzero x v).mpr he
  exact hn hk

theorem card_same_block (c : Block m → Bool) (x : Label m)
    (v : Block m) (s t : Fin 10) (hs : Survives x (at v s)) (ht : Survives x (at v t)) :
    CardAdj c x ⟨at v s,hs⟩ ⟨at v t,ht⟩ ↔
      LocalCardAdj (isLeft v) (isRight v) (c v) (kind x v) s t := by
  have hs' := (survives_iff x v s).mp hs
  have ht' := (survives_iff x v t).mp ht
  simp only [CardAdj, LocalCardAdj, ne_eq, Subtype.mk.injEq, at,
    Prod.mk.injEq, true_and, hs', ht']
  rw [same_block_adj c v s t]
  by_cases hk : kind x v=0
  · have hn := no_parent_in_other_block c x v hk s
    simp [hk, hn]
  · have hp := kind_parent x v hk
    simp only [hp, same_block_adj, hk, true_and]

theorem card_different_blocks (c : Block m → Bool) (x : Label m)
    (u v : CardVertex m x) (h : u.1.1 ≠ v.1.1) :
    CardAdj c x u v ↔ Connector u.1 v.1 ∨ Connector v.1 u.1 := by
  have huv : u≠v := by intro he; subst v; exact h rfl
  have hn : ¬ (Adj c u.1 (leafParent x) ∧ Adj c (leafParent x) v.1) := by
    rintro ⟨hu,hv⟩
    exact h ((parent_same_block c x u.1 (adj_symm c hu)).trans
      (parent_same_block c x v.1 hv).symm)
  simp [CardAdj,huv,hn,Adj,h]

/-- Suppression creates no duplicate edge in any card of this family. -/
theorem suppressed_edge_is_new (c : Block m → Bool) (x : Label m)
    (u v : CardVertex m x) (huv : u≠v)
    (hu : Adj c u.1 (leafParent x)) (hv : Adj c (leafParent x) v.1) :
    ¬ Adj c u.1 v.1 := by
  rcases u with ⟨⟨a,s⟩,hs⟩
  rcases v with ⟨⟨b,t⟩,ht⟩
  have ha := parent_same_block c x (at a s) (adj_symm c hu)
  have hb := parent_same_block c x (at b t) hv
  have hab : a=b := ha.trans hb.symm
  subst b
  have hk := (kind_nonzero x a).mpr ha
  have hp := kind_parent x a hk
  rw [hp,same_block_adj] at hu hv
  rw [same_block_adj]
  exact local_leaf_parent_nonadjacent _ _ _ _ hk
    (kind_geometry x a).1 (kind_geometry x a).2 s t
    (by intro he; subst t; exact huv rfl)
    ((survives_iff x a s).mp hs) ((survives_iff x a t).mp ht) hu hv

end LinearCFI
