module

public import SparseBirooted.Defs

@[expose] public section

namespace SparseBirooted

variable {α β : Type}

@[simp] theorem mem_map_inl (T : Tree α) (a : α) :
    (T.map (Sum.inl : α → α ⊕ β)).Mem (.inl a) ↔ T.Mem a := by
  induction T with
  | leaf b => simp [Tree.map, Tree.Mem]
  | fork l r ihl ihr => simp [Tree.map, Tree.Mem, ihl, ihr]

@[simp] theorem not_mem_map_inr (T : Tree α) (b : β) :
    ¬ (T.map (Sum.inl : α → α ⊕ β)).Mem (.inr b) := by
  induction T with
  | leaf a => simp [Tree.map, Tree.Mem]
  | fork l r ihl ihr => simp [Tree.map, Tree.Mem, ihl, ihr]

@[simp] theorem unique_map_inl (T : Tree α) :
    (T.map (Sum.inl : α → α ⊕ β)).Unique ↔ T.Unique := by
  induction T with
  | leaf a => simp [Tree.map, Tree.Unique]
  | fork l r ihl ihr =>
    simp only [Tree.map, Tree.Unique, ihl, ihr]
    constructor
    · rintro ⟨hl,hr,h⟩
      exact ⟨hl,hr,fun a ha hb => h (.inl a) ((mem_map_inl ..).2 ha) ((mem_map_inl ..).2 hb)⟩
    · rintro ⟨hl,hr,h⟩
      refine ⟨hl,hr,?_⟩
      intro v hv hw
      cases v with
      | inl a => exact h a ((mem_map_inl ..).1 hv) ((mem_map_inl ..).1 hw)
      | inr b => exact not_mem_map_inr l b hv

@[simp] theorem clade_map_inl (T : Tree α) (a b c d : α) :
    (T.map (Sum.inl : α → α ⊕ β)).Clade (.inl a) (.inl b) (.inl c) (.inl d) ↔
    T.Clade a b c d := by
  induction T with
  | leaf v => simp [Tree.map, Tree.Clade]
  | fork l r ihl ihr => simp [Tree.map, Tree.Clade, ihl, ihr]

/-- `lem:restrict` Tagging leaves preserves and reflects display. -/
theorem displays_map_inl (T : Tree α) (q : Quartet α) :
    Displays (T.map (Sum.inl : α → α ⊕ β)) (q.map Sum.inl) ↔ Displays T q := by
  simp [Displays, Quartet.map]

attribute [simp] displays_map_inl

theorem root_clade (T : Tree α) (a b c d : α)
    (ha : T.Mem a) (hb : T.Mem b) (hc : ¬ T.Mem c) (hd : ¬ T.Mem d) :
    T.Clade a b c d := by
  cases T with
  | leaf v => exact ⟨ha,hb,hc,hd⟩
  | fork l r => exact Or.inl ⟨ha,hb,hc,hd⟩

@[simp] theorem mem_join (l r : Option (Tree α)) (a : α) :
    optMem (join l r) a ↔ optMem l a ∨ optMem r a := by
  cases l <;> cases r <;> simp [join, optMem, Tree.Mem]

theorem clade_join (l r : Option (Tree α)) (a b c d : α) :
    optClade (join l r) a b c d ↔
    ((optMem l a ∨ optMem r a) ∧ (optMem l b ∨ optMem r b) ∧
    ¬ (optMem l c ∨ optMem r c) ∧ ¬ (optMem l d ∨ optMem r d)) ∨
    optClade l a b c d ∨ optClade r a b c d := by
  cases l with
  | none =>
    cases r with
    | none => simp [join, optClade, optMem]
    | some r =>
      simp only [join, optClade, optMem, false_or]
      constructor
      · exact Or.inr
      · rintro (h | h)
        · exact root_clade r a b c d h.1 h.2.1 h.2.2.1 h.2.2.2
        · exact h
  | some l =>
    cases r with
    | none =>
      simp only [join, optClade, optMem, or_false]
      constructor
      · exact Or.inr
      · rintro (h | h)
        · exact root_clade l a b c d h.1 h.2.1 h.2.2.1 h.2.2.2
        · exact h
    | some r => rfl

/-- `lem:restrict` Erasing fresh labels preserves membership for each original label. -/
theorem mem_erase (T : Tree (α ⊕ β)) (a : α) :
    optMem (erase T) a ↔ T.Mem (.inl a) := by
  induction T with
  | leaf v => cases v <;> simp [erase, optMem, Tree.Mem]
  | fork l r ihl ihr => simp [erase, Tree.Mem, ihl, ihr]

attribute [simp] mem_erase

/-- `lem:restrict` Erasing fresh labels preserves separation of the original labels. -/
theorem clade_erase (T : Tree (α ⊕ β)) (a b c d : α) :
    optClade (erase T) a b c d ↔ T.Clade (.inl a) (.inl b) (.inl c) (.inl d) := by
  induction T with
  | leaf v => cases v <;> simp [erase, optClade, Tree.Clade]
  | fork l r ihl ihr =>
    simp only [erase, clade_join, mem_erase, ihl, ihr, Tree.Clade]

attribute [simp] clade_erase

theorem unique_join (l r : Option (Tree α))
    (hl : optUnique l) (hr : optUnique r)
    (hdis : ∀ a, optMem l a → ¬ optMem r a) : optUnique (join l r) := by
  cases l <;> cases r <;> simp_all [join, optUnique, optMem, Tree.Unique]

/-- `lem:restrict` Erasure retains uniqueness in the surviving tree. -/
theorem unique_erase (T : Tree (α ⊕ β)) (h : T.Unique) : optUnique (erase T) := by
  induction T with
  | leaf v => cases v <;> simp [erase, optUnique, Tree.Unique]
  | fork l r ihl ihr =>
    rcases h with ⟨hl,hr,hd⟩
    apply unique_join _ _ (ihl hl) (ihr hr)
    intro a ha hb
    exact hd (.inl a) ((mem_erase ..).1 ha) ((mem_erase ..).1 hb)

/-- `lem:restrict` A displayed quartet on original labels survives erasure. -/
theorem displays_erase (T : Tree (α ⊕ β)) (q : Quartet α)
    (h : Displays T (q.map Sum.inl)) :
    ∃ S : Tree α, erase T = some S ∧ Displays S q := by
  have hm : optMem (erase T) q.a := (mem_erase ..).2 h.1
  cases he : erase T with
  | none => simp [he, optMem] at hm
  | some S =>
    refine ⟨S,rfl,?_⟩
    have ma := mem_erase T q.a
    have mb := mem_erase T q.b
    have mc := mem_erase T q.c
    have md := mem_erase T q.d
    have ca := clade_erase T q.a q.b q.c q.d
    have cc := clade_erase T q.c q.d q.a q.b
    simp only [he,optMem,optClade] at ma mb mc md ca cc
    exact ⟨ma.mpr h.1,mb.mpr h.2.1,mc.mpr h.2.2.1,md.mpr h.2.2.2.1,
      h.2.2.2.2.elim (fun hh => Or.inl (ca.mpr hh)) (fun hh => Or.inr (cc.mpr hh))⟩

end SparseBirooted
