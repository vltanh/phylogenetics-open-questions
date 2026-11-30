import Std

/-! The explicit decomposition of a block. Mark its reticulations; every
unmarked vertex has at most one parent. The bags are indexed by a top
node and one node per vertex. The top-node bag contains all marks. -/
namespace BlockBags

variable {V : Type}

def UniqueParentOutside (arc : V → V → Prop) (marked : V → Prop) : Prop :=
  ∀ ⦃v⦄, ¬marked v → ∀ ⦃u w⦄, arc u v → arc w v → u = w

noncomputable def parent (arc : V → V → Prop) (marked : V → Prop) (v : V) : Option V :=
  open Classical in
  if h : ¬marked v ∧ ∃ u, ¬marked u ∧ arc u v then some (Classical.choose h.2)
  else none

theorem parent_sound {arc : V → V → Prop} {marked : V → Prop} {u v}
    (hp : parent arc marked v = some u) : ¬marked u ∧ arc u v := by
  classical
  unfold parent at hp
  split at hp
  next h =>
    cases hp
    exact Classical.choose_spec h.2
  next => contradiction

theorem parent_of_arc {arc : V → V → Prop} {marked : V → Prop}
    (h : UniqueParentOutside arc marked) {u v}
    (hu : ¬marked u) (hv : ¬marked v) (edge : arc u v) :
    parent arc marked v = some u := by
  classical
  have ex : ¬marked v ∧ ∃ x, ¬marked x ∧ arc x v := ⟨hv, u, hu, edge⟩
  simp only [parent, dif_pos ex]
  exact congrArg some (h hv (Classical.choose_spec ex.2).2 edge)

/-- A parent relation indexed by an option forms a tree when all vertices
reach the distinguished top node in finitely many parent steps. -/
inductive ReachesTop (p : V → Option V) : Option V → Prop where
  | top : ReachesTop p none
  | child {v} : ReachesTop p (p v) → ReachesTop p (some v)

theorem rooted {arc : V → V → Prop} {marked : V → Prop} (rank : V → Nat)
    (order : ∀ ⦃u v⦄, arc u v → rank u < rank v) (v : V) :
    ReachesTop (parent arc marked) (some v) := by
  apply ReachesTop.child
  cases hp : parent arc marked v with
  | none => exact .top
  | some u => exact rooted rank order u
termination_by rank v
decreasing_by exact order (parent_sound hp).2

/-- Each vertex in the block is the index of a bag; the root has index none. -/
def Bag (arc : V → V → Prop) (marked : V → Prop) (t : Option V) (v : V) : Prop :=
  marked v ∨ t = some v ∨ ∃ x, t = some x ∧ parent arc marked x = some v

theorem contains_vertex (arc : V → V → Prop) (marked : V → Prop) (v : V) :
    Bag arc marked (some v) v := Or.inr (Or.inl rfl)

theorem covers_arc {arc : V → V → Prop} {marked : V → Prop}
    (h : UniqueParentOutside arc marked) {u v} (a : arc u v) :
    ∃ t, Bag arc marked t u ∧ Bag arc marked t v := by
  by_cases hu : marked u
  · exact ⟨some v, Or.inl hu, contains_vertex ..⟩
  by_cases hv : marked v
  · exact ⟨some u, contains_vertex .., Or.inl hv⟩
  exact ⟨some v, Or.inr (Or.inr ⟨v, rfl, parent_of_arc h hu hv a⟩), contains_vertex ..⟩

/-- Running intersection: every marked vertex occurs everywhere, and for
each other vertex the set of bags containing it is a star at its home bag. -/
theorem occurrences (arc : V → V → Prop) (marked : V → Prop) (v : V) :
    (∀ t, Bag arc marked t v) ∨
    (∀ t, Bag arc marked t v ↔
      t = some v ∨ ∃ x, t = some x ∧ parent arc marked x = some v) := by
  by_cases h : marked v
  · exact Or.inl (fun _ => Or.inl h)
  · exact Or.inr (fun _ => ⟨fun hb => hb.resolve_left h, Or.inr⟩)

/-- An explicit size bound: each bag admits an injection into k+2 slots
whenever the marked vertices admit an injection into k slots. -/
theorem width {arc : V → V → Prop} {marked : V → Prop} {k : Nat}
    (tag : {v // marked v} → Fin k)
    (inj : ∀ x y, tag x = tag y → x = y) (t : Option V) :
    ∃ slot : {v // Bag arc marked t v} → Fin (k+2),
      ∀ x y, slot x = slot y → x = y := by
  classical
  let slot (x : {v // Bag arc marked t v}) : Fin (k+2) :=
    if hx : marked x.val then ⟨(tag ⟨x.val, hx⟩).val, by have := (tag ⟨x.val, hx⟩).isLt; omega⟩
    else if t = some x.val then ⟨k, by omega⟩ else ⟨k+1, by omega⟩
  refine ⟨slot, ?_⟩
  intro x y he
  apply Subtype.ext
  have e := congrArg Fin.val he
  by_cases hx : marked x.val <;> by_cases hy : marked y.val
  · simp only [slot, dif_pos hx, dif_pos hy] at e
    exact congrArg (fun z : {v // marked v} => z.val) (inj ⟨_, hx⟩ ⟨_, hy⟩ (Fin.ext e))
  · have lt := (tag ⟨x.val, hx⟩).isLt
    by_cases h : t = some y.val <;> simp [slot, hx, hy, h] at e <;> omega
  · have lt := (tag ⟨y.val, hy⟩).isLt
    by_cases h : t = some x.val <;> simp [slot, hx, hy, h] at e <;> omega
  · by_cases tx : t = some x.val <;> by_cases ty : t = some y.val
    · exact Option.some.inj (tx.symm.trans ty)
    · simp only [slot, dif_neg hx, dif_neg hy, if_pos tx, if_neg ty] at e
      omega
    · simp only [slot, dif_neg hx, dif_neg hy, if_neg tx, if_pos ty] at e
      omega
    · obtain ⟨a, ha, pa⟩ := (x.property.resolve_left hx).resolve_left tx
      obtain ⟨b, hb, pb⟩ := (y.property.resolve_left hy).resolve_left ty
      cases Option.some.inj (ha.symm.trans hb)
      exact Option.some.inj (pa.symm.trans pb)

end BlockBags
