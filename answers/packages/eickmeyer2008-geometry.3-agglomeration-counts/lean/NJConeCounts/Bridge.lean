import NJConeCounts.Defs

namespace NJConeCounts
variable {α : Type*} [DecidableEq α]

@[simp] theorem support_nil (B : Finset α) : support B [] = B := by
  simp [support]

@[simp] theorem support_cons (B : Finset α) (v p : α) (xs : List (α × α)) :
    support B ((v, p) :: xs) = insert v (support B xs) := by
  ext x
  simp [support, or_left_comm, or_assoc]

@[simp] theorem support_insert (B : Finset α) (v : α) (xs : List (α × α)) :
    support (insert v B) xs = insert v (support B xs) := by
  ext x
  simp [support, or_assoc]

/-- Concatenation of growth traces composes their evolving vertex sets. -/
theorem grow_append (B : Finset α) (xs ys : List (α × α)) :
    Grow B (xs ++ ys) ↔ Grow B xs ∧ Grow (support B xs) ys := by
  induction xs generalizing B with
  | nil => simp [Grow]
  | cons vp xs ih =>
    rcases vp with ⟨v, p⟩
    simp only [List.cons_append, Grow, support_cons]
    rw [ih]
    simp [and_assoc]

/-- Reversal is the actual peel/growth correspondence, with no counting premise. -/
theorem peel_iff_reverse_growth (B : Finset α) (xs : List (α × α)) :
    Peel B xs ↔ Grow B xs.reverse := by
  induction xs with
  | nil => simp [Peel, Grow]
  | cons vp xs ih =>
    rcases vp with ⟨v, p⟩
    rw [List.reverse_cons, grow_append]
    simp only [Peel, Grow, and_true]
    rw [← ih]
    have hs : support B xs.reverse = support B xs := by
      simp [support]
    rw [hs]
    tauto

/-- Every endpoint of every encoded edge is present in the encoded tree. -/
theorem edge_endpoints (a b : α) (xs : List (α × α))
    (h : Peel {a, b} xs) {u v : α} (he : (u, v) ∈ edgeSet a b xs) :
    u ∈ support {a, b} xs ∧ v ∈ support {a, b} xs := by
  induction xs with
  | nil =>
    simp only [edgeSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [support]
  | cons vp xs ih =>
    rcases vp with ⟨x, p⟩
    rcases h with ⟨hx, hp, ht⟩
    simp only [edgeSet, Finset.mem_insert, Prod.mk.injEq] at he
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | he
    · rw [support_cons]
      exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hp⟩
    · rw [support_cons]
      exact ⟨Finset.mem_insert_of_mem hp, Finset.mem_insert_self _ _⟩
    · rcases ih ht he with ⟨hu, hv⟩
      rw [support_cons]
      exact ⟨Finset.mem_insert_of_mem hu, Finset.mem_insert_of_mem hv⟩

/-- A peel event deletes a genuine degree-one vertex of the remaining skeleton. -/
theorem peel_head_is_leaf (a b v p : α) (xs : List (α × α))
    (h : Peel {a, b} ((v, p) :: xs)) (z : α) :
    (v, z) ∈ edgeSet a b ((v, p) :: xs) ↔ z = p := by
  rcases h with ⟨hv, hp, ht⟩
  have hvp : v ≠ p := by
    intro e
    apply hv
    simpa [e] using hp
  constructor
  · intro he
    simp only [edgeSet, Finset.mem_insert] at he
    rcases he with he | he | he
    · exact congrArg Prod.snd he
    · exact False.elim (hvp (congrArg Prod.fst he))
    · exact False.elim (hv (edge_endpoints a b xs ht he).1)
  · intro hz
    subst z
    simp [edgeSet]

/-- For a degree-three phylogenetic vertex, a core leaf has exactly two boughs. -/
theorem leaf_has_two_boughs (internal external : ℕ)
    (hdegree : internal + external = 3) (hleaf : internal = 1) : external = 2 := by
  omega

@[simp] theorem edgeSet_swap (a b : α) (xs : List (α × α)) :
    edgeSet b a xs = edgeSet a b xs := by
  induction xs with
  | nil => simp [edgeSet, Finset.pair_comm]
  | cons vp xs ih => cases vp; simp [edgeSet, ih]

@[simp] theorem flip_flip {k : ℕ} (x : Encoding α k) : flip (flip x) = x := by
  rcases x with ⟨⟨a, b⟩, f⟩
  rfl

@[simp] theorem valid_flip {k : ℕ} (E : Finset (α × α)) (x : Encoding α k) :
    Valid E (flip x) ↔ Valid E x := by
  simp [Valid, flip, moves, Finset.pair_comm]

section Quotient
variable [LinearOrder α] [Fintype α] (k : ℕ) (E : Finset (α × α))

noncomputable def canonical (x : RawTrace k E) : ConeTrace k E :=
  if h : x.val.1.1 < x.val.1.2 then
    ⟨x.val, h, x.property.2⟩
  else
    ⟨flip x.val, lt_of_le_of_ne (le_of_not_gt h) (Ne.symm x.property.1),
      (valid_flip E x.val).2 x.property.2⟩

noncomputable def orientation (x : RawTrace k E) : Bool :=
  if x.val.1.1 < x.val.1.2 then false else true

noncomputable def orient (x : ConeTrace k E) (b : Bool) : RawTrace k E :=
  if b then
    ⟨flip x.val, Ne.symm (ne_of_lt x.property.1), (valid_flip E x.val).2 x.property.2⟩
  else
    ⟨x.val, ne_of_lt x.property.1, x.property.2⟩

/-- Only the final two vertex orientations are identified, within a fixed edge set. -/
noncomputable def terminalPairEquiv : RawTrace k E ≃ ConeTrace k E × Bool where
  toFun x := (canonical k E x, orientation k E x)
  invFun x := orient k E x.1 x.2
  left_inv x := by
    by_cases h : x.val.1.1 < x.val.1.2
    · apply Subtype.ext
      simp [canonical, orientation, orient, h]
    · apply Subtype.ext
      simp [canonical, orientation, orient, h]
  right_inv x := by
    rcases x with ⟨c, b⟩
    cases b
    · apply Prod.ext
      · apply Subtype.ext
        simp [orient, canonical, c.property.1]
      · simp [orient, orientation, c.property.1]
    · have hnot : ¬c.val.1.2 < c.val.1.1 := not_lt_of_ge (le_of_lt c.property.1)
      apply Prod.ext
      · apply Subtype.ext
        simp [orient, canonical, flip, hnot]
      · simp [orient, orientation, flip, hnot]

theorem terminal_pair_bijection :
    Nonempty (RawTrace k E ≃ ConeTrace k E × Bool) :=
  ⟨terminalPairEquiv k E⟩

/-- Exact cardinality of the final-pair quotient, not an informal division by two. -/
theorem raw_card_twice_cone_card :
    Fintype.card (RawTrace k E) = 2 * Fintype.card (ConeTrace k E) := by
  rw [Fintype.card_congr (terminalPairEquiv k E), Fintype.card_prod]
  simp [Nat.mul_comm]

end Quotient
end NJConeCounts
