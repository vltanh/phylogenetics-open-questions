module
public import BeamDependence.Defs

@[expose] public section

namespace BeamDependence

inductive PairPath : List Char → List Char → PairAlignment → Prop
  | empty : PairPath [] [] []
  | left {a b A} (x : Char) : PairPath a b A → PairPath (x :: a) b ((some x, none) :: A)
  | right {a b A} (y : Char) : PairPath a b A → PairPath a (y :: b) ((none, some y) :: A)
  | both {a b A} (x y : Char) : PairPath a b A → PairPath (x :: a) (y :: b) ((some x, some y) :: A)

theorem PairPath.valid {a b A} (h : PairPath a b A) : validPair a b A := by
  induction h with
  | empty => simp [validPair]
  | left x _ h | right x _ h | both x y _ h =>
      rcases h with ⟨ha, hb, hg⟩
      simp [validPair, ha, hb, hg]

theorem pairPath_of_valid {a b A} (h : validPair a b A) : PairPath a b A := by
  induction A generalizing a b with
  | nil =>
      obtain ⟨rfl, rfl, _⟩ := h
      exact .empty
  | cons col A ih =>
      obtain ⟨x, y⟩ := col
      rcases x with _ | x <;> rcases y with _ | y
      · simp [validPair] at h
      · obtain ⟨ha, hb, hg⟩ := h
        simp at hb
        obtain rfl := hb
        apply PairPath.right
        exact ih ⟨ha, rfl, fun hm => hg (List.mem_cons_of_mem _ hm)⟩
      · obtain ⟨ha, hb, hg⟩ := h
        simp at ha
        obtain rfl := ha
        apply PairPath.left
        exact ih ⟨rfl, hb, fun hm => hg (List.mem_cons_of_mem _ hm)⟩
      · obtain ⟨ha, hb, hg⟩ := h
        simp at ha hb
        obtain rfl := ha
        obtain rfl := hb
        apply PairPath.both
        exact ih ⟨rfl, rfl, fun hm => hg (List.mem_cons_of_mem _ hm)⟩

structure Best (s : Scoring) (p : PairAlignment → Prop) where
  value : ℤ
  alignments : List PairAlignment
  nonempty : alignments ≠ []
  bound : ∀ A, p A → pairScore s A ≤ value
  spec : ∀ A, A ∈ alignments ↔ p A ∧ pairScore s A = value

def Best.relabel {s : Scoring} {p q : PairAlignment → Prop}
    (r : Best s p) (h : ∀ A, p A ↔ q A) : Best s q where
  value := r.value
  alignments := r.alignments
  nonempty := r.nonempty
  bound A ha := r.bound A ((h A).mpr ha)
  spec A := (r.spec A).trans (and_congr_left' (h A))

def Best.single (s : Scoring) (A : PairAlignment) : Best s (fun B => B = A) where
  value := pairScore s A
  alignments := [A]
  nonempty := by simp
  bound := by rintro _ rfl; rfl
  spec := by
    intro B
    simp only [List.mem_singleton]
    exact ⟨fun h => ⟨h, congrArg _ h⟩, And.left⟩

def Best.prefix {s : Scoring} {p : PairAlignment → Prop} (c : PairColumn) (r : Best s p) :
    Best s (fun A => ∃ B, p B ∧ c :: B = A) where
  value := pairColumnScore s c + r.value
  alignments := r.alignments.map (List.cons c)
  nonempty := by simpa using r.nonempty
  bound := by
    rintro _ ⟨B, hb, rfl⟩
    simpa [pairScore] using add_le_add_left (r.bound B hb) (pairColumnScore s c)
  spec := by
    intro A
    constructor
    · rintro h
      obtain ⟨B, hb, rfl⟩ := List.mem_map.mp h
      exact ⟨⟨B, ((r.spec B).mp hb).1, rfl⟩, by
        change pairColumnScore s c + pairScore s B = pairColumnScore s c + r.value
        rw [((r.spec B).mp hb).2]⟩
    · rintro ⟨⟨B, hb, rfl⟩, heq⟩
      apply List.mem_map.mpr
      refine ⟨B, (r.spec B).mpr ⟨hb, ?_⟩, rfl⟩
      simpa [pairScore] using heq

def Best.merge {s : Scoring} {p q : PairAlignment → Prop} (r : Best s p) (t : Best s q) :
    Best s (fun A => p A ∨ q A) :=
  if h : t.value < r.value then
    { value := r.value, alignments := r.alignments, nonempty := r.nonempty
      bound := fun A hp => hp.elim (r.bound A) (fun hq => (t.bound A hq).trans h.le)
      spec := by
        intro A
        rw [r.spec]
        constructor
        · exact fun ⟨hp, heq⟩ => ⟨Or.inl hp, heq⟩
        · rintro ⟨hp | hq, heq⟩
          · exact ⟨hp, heq⟩
          · have hb := t.bound A hq
            omega }
  else if g : r.value < t.value then
    { value := t.value, alignments := t.alignments, nonempty := t.nonempty
      bound := fun A hp => hp.elim (fun hq => (r.bound A hq).trans g.le) (t.bound A)
      spec := by
        intro A
        rw [t.spec]
        constructor
        · exact fun ⟨hq, heq⟩ => ⟨Or.inr hq, heq⟩
        · rintro ⟨hp | hq, heq⟩
          · have hb := r.bound A hp
            omega
          · exact ⟨hq, heq⟩ }
  else
    { value := r.value, alignments := r.alignments ++ t.alignments
      nonempty := by simp [r.nonempty]
      bound := by
        intro A hp
        have eq : t.value = r.value := by omega
        exact hp.elim (r.bound A) (fun hq => eq ▸ t.bound A hq)
      spec := by
        intro A
        have eq : t.value = r.value := by omega
        simp only [List.mem_append, r.spec, t.spec, eq, or_and_right] }

inductive PairRow (s : Scoring) (a : List Char) : List Char → Type
  | empty : Best s (PairPath a []) → PairRow s a []
  | cons {b} (y : Char) : Best s (PairPath a (y :: b)) → PairRow s a b → PairRow s a (y :: b)

def PairRow.best {s : Scoring} {a b : List Char} : PairRow s a b → Best s (PairPath a b)
  | .empty r => r
  | .cons _ r _ => r

def emptyRow (s : Scoring) : (b : List Char) → PairRow s [] b
  | [] => .empty <| (Best.single s []).relabel (by
      intro A
      exact ⟨fun h => h ▸ .empty, fun h => by cases h; rfl⟩)
  | y :: b =>
      let tail := emptyRow s b
      .cons y ((tail.best.prefix (none, some y)).relabel (by
        intro A
        exact ⟨fun ⟨B, hb, hB⟩ => hB ▸ .right y hb, fun h => by
          cases h with
          | right _ hv => exact ⟨_, hv, rfl⟩⟩)) tail

def PairRow.extend {s : Scoring} {a b : List Char} (x : Char) :
    PairRow s a b → PairRow s (x :: a) b
  | .empty r => .empty <| (r.prefix (some x, none)).relabel (by
      intro A
      exact ⟨fun ⟨B, hb, hB⟩ => hB ▸ .left x hb, fun h => by
        cases h with
        | left _ hv => exact ⟨_, hv, rfl⟩⟩)
  | .cons y r prev =>
      let tail := prev.extend x
      let left := r.prefix (some x, none)
      let right := tail.best.prefix (none, some y)
      let both := prev.best.prefix (some x, some y)
      .cons y (((left.merge right).merge both).relabel (by
        intro A
        constructor
        · rintro ((⟨B, hb, hB⟩ | ⟨B, hb, hB⟩) | ⟨B, hb, hB⟩)
          · exact hB ▸ .left x hb
          · exact hB ▸ .right y hb
          · exact hB ▸ .both x y hb
        · intro h
          cases h with
          | left _ hv => exact Or.inl (Or.inl ⟨_, hv, rfl⟩)
          | right _ hv => exact Or.inl (Or.inr ⟨_, hv, rfl⟩)
          | both _ _ hv => exact Or.inr ⟨_, hv, rfl⟩)) tail

def bestRow (s : Scoring) : (a b : List Char) → PairRow s a b
  | [], b => emptyRow s b
  | x :: a, b => (bestRow s a b).extend x

theorem bestPair_iff {s : Scoring} {a b : List Char} {A : PairAlignment} :
    optimalPair s a b A ↔ A ∈ (bestRow s a b).best.alignments := by
  let r := (bestRow s a b).best
  change optimalPair s a b A ↔ A ∈ r.alignments
  constructor
  · rintro ⟨hv, ho⟩
    have ha := pairPath_of_valid hv
    have le := r.bound A ha
    obtain ⟨B, hb⟩ := List.exists_mem_of_ne_nil _ r.nonempty
    obtain ⟨hp, he⟩ := (r.spec B).mp hb
    have ge := ho B hp.valid
    exact (r.spec A).mpr ⟨ha, by omega⟩
  · intro ha
    obtain ⟨hp, he⟩ := (r.spec A).mp ha
    exact ⟨hp.valid, fun B hb => he ▸ r.bound B (pairPath_of_valid hb)⟩

end BeamDependence
