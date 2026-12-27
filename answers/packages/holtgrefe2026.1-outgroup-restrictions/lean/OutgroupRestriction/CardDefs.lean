module

public import OutgroupRestriction.Defs

set_option autoImplicit false

@[expose] public section

namespace OutgroupRestriction

/-- A rooted deletion whose normalization is `view`. A nonempty `loss` identifies the
edge carrying the redundant diamond by its proper cluster of descendant leaves. -/
structure Card (L V : Type*) where
  view : V
  loss : Finset L

/-- Ordered pairs separated by the lost block following deletion of `y`. -/
def traceCut {L : Type*} (S A : Finset L) (y : L) : L → L → Prop :=
  fun u v => u ∈ A ∧ v ∈ S ∧ v ∉ A ∧ u ≠ y ∧ v ≠ y

/-- Combine probes at `y` and `z` using a point `t` seen by both. -/
noncomputable def decodeCut {L : Type*} (S : Finset L) (t : L)
    (P Q : L → L → Prop) : Finset L := by
  classical
  exact if ∃ v ∈ S, P t v ∨ Q t v then S.filter fun v => ¬ (P t v ∨ Q t v)
        else S.filter fun u => P u t ∨ Q u t

/-- A redundant block disappears when deletion leaves no taxon outside
its descendant cluster. An empty descendant cluster already codes absence. -/
def trimCut {L : Type*} [DecidableEq L] (S A : Finset L) (y : L) : Finset L :=
  if A.erase y = S.erase y then ∅ else A.erase y

def incidence {L : Type*} (S A : Finset L) : L → L → Prop :=
  fun u v => u ∈ A ∧ v ∈ S ∧ v ∉ A

/-- The entry and exit degrees of a hidden block balance. At least one
reticulation disappears before a card with a redundant block can arise. -/
def BlockBudget (outside : ℕ) : Prop :=
  ∃ before tree hidden : ℕ, before ≤ 3 ∧ hidden + outside < before ∧
    tree + 2 * hidden = 2 * tree + hidden ∧ 3 ≤ tree + hidden

/-- The per-deletion facts for a simple rooted network of level at most three.
The probe takes a further ordinary deletion and reads the lost cluster. -/
def CardLaws {L V : Type*} [DecidableEq L] (S : Finset L) (count : V → ℕ)
    (probe : Card L V → L → Finset L) (D : L → Card L V) : Prop :=
  ∀ x ∈ S, (D x).loss ⊂ S.erase x ∧
    ((D x).loss ≠ ∅ → BlockBudget (count (D x).view)) ∧
    (∀ y ∈ S.erase x, probe (D x) y = probe (D y) x) ∧
    (count (D x).view = 0 → ∀ y ∈ S.erase x,
      probe (D x) y = trimCut (S.erase x) (D x).loss y)

/-- Deleting a label outside a protecting set keeps a reticulation in view. -/
def ProtectedBy {L V : Type*} (S : Finset L) (k : ℕ) (count : V → ℕ)
    (D : L → Card L V) : Prop :=
  ∃ C ⊆ S, C.card ≤ k ∧ ∀ x ∈ S, x ∉ C → 0 < count (D x).view

/-- A cut cluster is a proper nontrivial descendant set of a bridge. -/
def HasSplit {L V : Type*} (S : Finset L) (v : V)
    (cut : V → Finset L → Prop) : Prop :=
  ∃ A ⊂ S, 2 ≤ A.card ∧ cut v A

/-- The cut-arc test of van Iersel and Moulton, on rooted restrictions. -/
def CutTest {L V : Type*} [DecidableEq L] (S : Finset L)
    (F : Finset L → V) (cut : V → Finset L → Prop) : Prop :=
  ∀ A ⊂ S, 2 ≤ A.card →
    (cut (F S) A ↔ ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∀ c ∈ S, c ∉ A →
      cut (F {a,b,c}) {a,b})

/-- Agreement on all restrictions of sizes from two through the arity bound. -/
def Agree {L V : Type*} (X : Finset L) (q : ℕ) (F G : Finset L → V) : Prop :=
  ∀ S ⊆ X, 2 ≤ S.card → S.card ≤ q → F S = G S

/-- Restriction data for a simple piece. The visible card is its induced
normalized restriction. -/
def SimpleCards {L V : Type*} [DecidableEq L] (S : Finset L) (k : ℕ)
    (count : V → ℕ) (probe : Card L V → L → Finset L)
    (cards : V → L → Card L V) (F : Finset L → V) : Prop :=
  CardLaws S count probe (cards (F S)) ∧ ProtectedBy S k count (cards (F S)) ∧
  ∀ x ∈ S, (cards (F S) x).view = F (S.erase x)

end OutgroupRestriction
