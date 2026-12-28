module

public import OutgroupRestriction.ArmDefs
public import OutgroupRestriction.CardDefs

set_option autoImplicit false

@[expose] public section

namespace OutgroupRestriction

/-- A simple piece with no eligible leaf. Its frame includes the terminal
labels. Rigid sides have fixed indices. The other arms allow a common exchange. -/
structure Profile (L B I : Type*) where
  frame : B
  fixed : I → List L
  left : List L
  right : List L

def SameProfile {L B I : Type*} (P Q : Profile L B I) : Prop :=
  P.frame = Q.frame ∧ P.fixed = Q.fixed ∧ ArmsEq P.left P.right Q.left Q.right

def SamePair {L B I : Type*} [DecidableEq L] (x y : L)
    (P Q : Profile L B I) : Prop :=
  P.frame = Q.frame ∧ (∀ i, onPair x y (P.fixed i) = onPair x y (Q.fixed i)) ∧
  ArmsEq (onPair x y P.left) (onPair x y P.right)
    (onPair x y Q.left) (onPair x y Q.right)

/-- The terminal labels are exactly the deletions losing a reticulation.
Keeping them preserves the frame and the order of retained labels. -/
def TerminalLaws {L B I M : Type*} [DecidableEq L] (S : Finset L)
    (F : Finset L → M) (count : M → ℕ) (profile : M → Profile L B I) : Prop :=
  (∀ x ∈ (profile (F S)).left, x ∉ (profile (F S)).right) ∧
  ∃ C ⊆ S, ∃ v p d : ℕ, 2 ≤ v ∧ count (F S) ≤ 3 ∧
  2 * (v - 1) + p = 3 * v ∧ p + d = 2 * count (F S) ∧
  (d = 0 → S.card ≤ count (F S)) ∧ (0 < d → C.card < count (F S)) ∧
  (∀ x ∈ S, x ∈ C ↔ count (F (S.erase x)) < count (F S)) ∧
  ∀ (x y : L), ∀ Y ⊆ S, 3 ≤ Y.card → C ⊆ Y →
    (x ∈ S → x ∈ Y) → (y ∈ S → y ∈ Y) →
    SamePair x y (profile (F S)) (profile (F Y))

/-- Both sides of a nontrivial bridge in an unrooted tree of blobs contain
at least two leaves. -/
def InteriorSplit {L M : Type*} [DecidableEq L] (S : Finset L) (v : M)
    (split : M → Finset L → Prop) : Prop :=
  ∃ A ⊆ S, 2 ≤ A.card ∧ 2 ≤ (S \ A).card ∧ split v A

/-- Rooted restriction data obtained by retaining an outgroup. -/
def anchored {L V M : Type*} [DecidableEq L] (o : L) (root : L → M → V)
    (F : Finset L → M) (T : Finset L) : V :=
  root o (F (insert o T))

/-- A rootable leaf lies on every retained source tree. An ineligible leaf
has a blob sample and a protecting set. -/
def EligibilityLaws {L M : Type*} [DecidableEq L] (S : Finset L)
    (k : ℕ) (o : L) (eligible : M → L → Prop) (F : Finset L → M) : Prop :=
  (∀ U T : Finset L, 3 ≤ U.card → o ∈ U → U ⊆ T → T ⊆ S →
    eligible (F T) o → eligible (F U) o) ∧
  (3 ≤ S.card → ¬ eligible (F S) o →
    ∃ R ⊆ S, 3 ≤ R.card ∧ o ∈ R ∧ ∃ C ⊆ R, C.card ≤ k ∧
      ∀ U ⊆ R, 3 ≤ U.card → o ∈ U → C ⊆ U → ¬ eligible (F U) o)

end OutgroupRestriction
