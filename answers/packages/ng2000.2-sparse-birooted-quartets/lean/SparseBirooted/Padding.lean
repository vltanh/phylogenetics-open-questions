module

public import SparseBirooted.Trees

@[expose] public section

namespace SparseBirooted

variable {α : Type}

@[simp] theorem mem_padTree_inl (T : Tree α) (p : Nat) (a : α) :
    (padTree T p).Mem (.inl a) ↔ T.Mem a := by
  induction p with
  | zero => simp [padTree]
  | succ p ih => simp [padTree, Tree.Mem, ih]

@[simp] theorem mem_padTree_inr (T : Tree α) (p i : Nat) (b : Bool) :
    (padTree T p).Mem (.inr (i,b)) ↔ i < p := by
  induction p with
  | zero => simp [padTree]
  | succ p ih =>
    cases b <;> simp [padTree, Tree.Mem, ih] <;> omega

@[simp] theorem mem_padTaxa_inl (L : List α) (p : Nat) (a : α) :
    Sum.inl a ∈ padTaxa L p ↔ a ∈ L := by
  simp [padTaxa]

@[simp] theorem mem_padTaxa_inr (L : List α) (p i : Nat) (b : Bool) :
    Sum.inr (i,b) ∈ padTaxa L p ↔ i < p := by
  cases b <;> simp [padTaxa]

/-- `thm:anchor` Appending cherries preserves uniqueness. -/
theorem unique_padTree (T : Tree α) (h : T.Unique) (p : Nat) :
    (padTree T p).Unique := by
  induction p with
  | zero => exact (unique_map_inl T).2 h
  | succ p ih =>
    refine ⟨ih,?_,?_⟩
    · simp [Tree.Unique,Tree.Mem]
    · intro v hv hw
      simp only [Tree.Mem] at hw
      rcases hw with rfl | rfl
      · have := (mem_padTree_inr T p p false).1 hv
        omega
      · have := (mem_padTree_inr T p p true).1 hv
        omega

theorem display_fork_left (l r : Tree α) (q : Quartet α) (h : Displays l q) :
    Displays (.fork l r) q := by
  refine ⟨Or.inl h.1, Or.inl h.2.1, Or.inl h.2.2.1, Or.inl h.2.2.2.1, ?_⟩
  rcases h.2.2.2.2 with h | h
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inl h))

/-- `thm:anchor` The padded tree displays the tagged input quartets. -/
theorem display_old (T : Tree α) (q : Quartet α) (h : Displays T q) (p : Nat) :
    Displays (padTree T p) (q.map Sum.inl) := by
  induction p with
  | zero => exact (displays_map_inl T q).2 h
  | succ p ih => exact display_fork_left _ _ _ ih

/-- `thm:anchor` The padded tree displays each added quartet. -/
theorem display_new (T : Tree α) (x a : α) (hx : T.Mem x) (ha : T.Mem a)
    (p i : Nat) (hi : i < p) : Displays (padTree T p) (padQuartet x a i) := by
  induction p with
  | zero => omega
  | succ p ih =>
    by_cases hip : i < p
    · exact display_fork_left _ _ _ (ih hip)
    · have he : i = p := by omega
      subst i
      refine ⟨?_,?_,?_,?_,?_⟩
      · exact Or.inl ((mem_padTree_inl ..).2 hx)
      · exact Or.inl ((mem_padTree_inl ..).2 ha)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · right
        right
        right
        left
        simp [padQuartet,Tree.Mem]

theorem mem_padInput_old (Q : List (Quartet α)) (x a : α) (p : Nat)
    (q : Quartet α) (hq : q ∈ Q) : q.map Sum.inl ∈ padInput Q x a p := by
  unfold padInput
  exact List.mem_append_left _ (List.mem_map.mpr ⟨q,hq,rfl⟩)

theorem mem_padInput_new (Q : List (Quartet α)) (x a : α) (p i : Nat)
    (hi : i < p) : padQuartet x a i ∈ padInput Q x a p := by
  unfold padInput
  exact List.mem_append_right _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)

/-- `thm:anchor` Cherry padding preserves and reflects consistency. -/
theorem padding_iff (L : List α) (Q : List (Quartet α)) (x a : α)
    (hx : x ∈ L) (ha : a ∈ L) (p : Nat) :
    Consistent (padTaxa L p) (padInput Q x a p) ↔ Consistent L Q := by
  constructor
  · rintro ⟨T,hunique,hfull,hdisplay⟩
    have hmx : optMem (erase T) x := (mem_erase ..).2 ((hfull (.inl x)).2 ((mem_padTaxa_inl ..).2 hx))
    cases he : erase T with
    | none => simp [he,optMem] at hmx
    | some S =>
      refine ⟨S,?_,?_,?_⟩
      · have hs := unique_erase T hunique
        simpa [he,optUnique] using hs
      · intro b
        have hm := mem_erase T b
        simp only [he,optMem] at hm
        exact hm.trans ((hfull (.inl b)).trans (mem_padTaxa_inl L p b))
      · intro q hq
        have hqd : Displays T (q.map Sum.inl) := hdisplay _ (mem_padInput_old Q x a p q hq)
        obtain ⟨S',he',hs'⟩ := displays_erase T q hqd
        have hs : S' = S := by rw [he] at he'; exact (Option.some.inj he').symm
        simpa [hs] using hs'
  · rintro ⟨T,hunique,hfull,hdisplay⟩
    refine ⟨padTree T p,unique_padTree T hunique p,?_,?_⟩
    · intro v
      cases v with
      | inl b => simpa using hfull b
      | inr ib => obtain ⟨i,b⟩ := ib; simp
    · intro q hq
      simp only [padInput,List.mem_append,List.mem_map] at hq
      rcases hq with ⟨q',hq',rfl⟩ | ⟨i,hi,rfl⟩
      · exact display_old T q' (hdisplay q' hq') p
      · exact display_new T x a ((hfull x).2 hx) ((hfull a).2 ha) p i (List.mem_range.mp hi)

end SparseBirooted
