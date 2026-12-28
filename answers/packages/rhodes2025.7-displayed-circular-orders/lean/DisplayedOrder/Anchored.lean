import DisplayedOrder.Parity

namespace DisplayedOrder

/-- A circular order is rooted at a distinguished leaf outside t.  The ordinary
internal vertices of t are exactly the rotation variables.  The extra degree-2
root reuses v0; its rotation changes only the starting point on the circle. -/
def anchoredTree {L V : Type} (anchor : L) (v0 : V) (t : Tree L V) : Tree L V :=
  .node v0 (.leaf anchor) t

def anchoredWord {L V : Type} (anchor : L) (t : Tree L V) (b : V → Bool) : List L :=
  anchor :: Tree.word b t

theorem allowed_rotate (q : Q) (a : Taxon4) (xs : List Taxon4) :
    allowed q (a::xs) ↔ allowed q (xs++[a]) := by
  cases xs with
  | nil => simp [allowed,crosses]
  | cons b bs =>
      cases bs with
      | nil => simp [allowed,crosses]
      | cons c cs =>
          cases cs with
          | nil => simp [allowed,crosses]
          | cons d ds =>
              cases ds with
              | nil =>
                  cases h0 : side q a <;> cases h1 : side q b <;>
                    cases h2 : side q c <;> cases h3 : side q d <;>
                    simp [allowed,crosses,h0,h1,h2,h3]
              | cons e es => simp [allowed,crosses]

theorem anchor_extension_check {L V : Type} (anchor : L) (v0 : V)
    (t : Tree L V) (b : V → Bool) (select : L → Option Taxon4) (q : Q) :
    allowed q ((Tree.word b (anchoredTree anchor v0 t)).filterMap select) ↔
      allowed q ((anchoredWord anchor t b).filterMap select) := by
  cases hb : b v0
  · simp [Tree.word,anchoredTree,anchoredWord,hb]
  · cases ha : select anchor with
    | none => simp [Tree.word,anchoredTree,anchoredWord,hb,ha]
    | some a =>
        simpa [Tree.word,anchoredTree,anchoredWord,hb,ha,List.filterMap_append] using
          (allowed_rotate q a ((Tree.word b t).filterMap select)).symm

def SameAnchoredCircle {L V : Type} (t : Tree L V) (f g : V → Bool) : Prop :=
  Tree.word f t = Tree.word g t ∨ Tree.word f t = (Tree.word g t).reverse

theorem covered_word_injective {L V : Type} (t : Tree L V)
    (hn : (Tree.leaves t).Nodup) (cover : ∀ v : V, v ∈ Tree.vertices t)
    {f g : V → Bool} (h : Tree.word f t = Tree.word g t) : f = g := by
  funext v
  exact (Tree.word_eq_iff t hn f g).mp h v (cover v)

/-- Actual anchored leaf words have exactly global reflection ambiguity; unused
vertex labels are expressly excluded by `cover`. -/
theorem same_circle_iff {L V : Type} (t : Tree L V)
    (hn : (Tree.leaves t).Nodup) (cover : ∀ v : V, v ∈ Tree.vertices t)
    (f g : V → Bool) :
    SameAnchoredCircle t f g ↔ f = g ∨ f = fun v => !(g v) := by
  constructor
  · intro h
    rcases h with h | h
    · exact Or.inl (covered_word_injective t hn cover h)
    · apply Or.inr
      apply covered_word_injective t hn cover
      rw [Tree.complement_word]
      exact h
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Tree.complement_word g t)

/-- Normalized satisfying assignments are distinct circular orders, not merely
 distinct Boolean vectors. -/
theorem normalized_circle_injective {L V : Type} (t : Tree L V)
    (hn : (Tree.leaves t).Nodup) (cover : ∀ v : V, v ∈ Tree.vertices t)
    (es : List (Edge V)) (v0 : V) (f g : NormalSolution es v0)
    (h : SameAnchoredCircle t f.val.val g.val.val) : f = g := by
  rcases (same_circle_iff t hn cover f.val.val g.val.val).mp h with he | he
  · apply Subtype.ext
    apply Subtype.ext
    exact he
  · have hh := congrFun he v0
    rw [f.property,g.property] at hh
    contradiction

theorem normalization_preserves_circle {L V : Type} (t : Tree L V)
    (es : List (Edge V)) (v0 : V) (f : Solution es) :
    SameAnchoredCircle t (normalize es v0 f).val.val f.val := by
  cases h : f.val v0
  · apply Or.inl
    have he : (normalize es v0 f).val.val = f.val := by
      funext v
      change Bool.xor (f.val v) (f.val v0) = f.val v
      rw [h]
      cases f.val v <;> rfl
    rw [he]
  · apply Or.inr
    have he : (normalize es v0 f).val.val = fun v => !(f.val v) := by
      funext v
      change Bool.xor (f.val v) (f.val v0) = !(f.val v)
      rw [h]
      cases f.val v <;> rfl
    rw [he,Tree.complement_word]

/-- The dummy root does not add a variable, and all constraints are checked on
 the literal anchored leaf order. -/
theorem anchored_rotation_reduction {L V : Type} (anchor : L) (v0 : V)
    (t : Tree L V) (cs : List (Check L))
    (hc : ∀ c ∈ cs, Check.valid (anchoredTree anchor v0 t) c) (b : V → Bool) :
    (∀ c ∈ cs, allowed c.quartet ((anchoredWord anchor t b).filterMap c.select)) ↔
      Meets (generated v0 (anchoredTree anchor v0 t) cs) b := by
  rw [← rotation_reduction v0 (anchoredTree anchor v0 t) cs hc b]
  constructor
  · intro h c hm
    exact (anchor_extension_check anchor v0 t b c.select c.quartet).mpr (h c hm)
  · intro h c hm
    exact (anchor_extension_check anchor v0 t b c.select c.quartet).mp (h c hm)

end DisplayedOrder
