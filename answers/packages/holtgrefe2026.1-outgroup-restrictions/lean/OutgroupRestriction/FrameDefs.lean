module

public import OutgroupRestriction.PinDefs
public import OutgroupRestriction.WordDefs

set_option autoImplicit false

@[expose] public section

namespace OutgroupRestriction

/-- A pair comparison records the order on any common side and whether
two labels in one mirrored region lie in the same copy. -/
def PairData {L J : Type*} {m : ℕ} (A : Placement L J m)
    (before after : L → L → Prop) (order : L → L → Prop) (x y : L) : Prop :=
  order x y ∧ (∀ j, A.region x = some j → A.region y = some j →
    (before x y ↔ after x y))

/-- The generator and local readout laws. A marked restriction gives
an orbit map and pair comparisons for its labels. On the rooted boundary
c = k, separate trinet tests give each comparison. -/
def FrameLaws {L : Type*} (S : Finset L) (k : ℕ) (rooted : Prop)
    (seen : Finset L → Prop) (result : Prop) : Prop :=
  ∃ C ⊆ S, ∃ m : ℕ, C.card + m ≤ k ∧ ∃ A : Placement L ℕ m,
  ∃ before after order : L → L → Prop,
    BinaryParents m A.maps A.bit ∧ Transports A.maps A.ok ∧
    (∀ f ∈ A.maps, ∀ x ∈ S, A.ok f x → A.region x = none → A.wrong f x = false) ∧
    (∀ f ∈ A.maps, ∀ x ∈ S, ∀ y ∈ S, A.ok f x → A.ok f y →
      ∀ j, A.region x = some j → A.region y = some j →
        (A.wrong f x = A.wrong f y ↔ (before x y ↔ after x y))) ∧
    (∀ U ⊆ S, C ⊆ U → 3 ≤ U.card → seen U →
      (∃ f ∈ A.maps, ∀ x ∈ U, A.ok f x) ∧
      ∀ x ∈ U, ∀ y ∈ U, PairData A before after order x y) ∧
    (rooted → C.card = k → m = 0 → ∀ x ∈ S, ∀ y ∈ S,
      (∀ T ⊆ S, T.card = 3 → seen T) → PairData A before after order x y) ∧
    (Fitted S A → (∀ x ∈ S, ∀ y ∈ S, order x y) → result)

/-- Rooted graph data and ordinary nesting for families at arbitrary level.
No encoding premise appears here. -/
def DeckInput {L V B R : Type*} [DecidableEq L] (X : Finset L) (k : ℕ)
    (F G : Finset L → V) (cut : V → Finset L → Prop)
    (count : V → ℕ) (cuts : V → Finset (Finset L)) (path : V → L → L → Slots L B)
    (cards : V → L → Decorated L V B) (read : V → Finset L → R)
    (inside : Decorated L V B → Finset L → R) : Prop :=
  (∀ S ⊆ X, ∀ T ⊆ S, 2 ≤ T.card → F S = G S → F T = G T) ∧
  (∀ S ⊆ X, k + 2 ≤ S.card → CutTest S F cut ∧ CutTest S G cut) ∧
  (∀ S ⊆ X, ∀ A ⊂ S, 2 ≤ A.card → ∀ a ∈ A,
      cut (F S) A → cut (G S) A → F A = G A →
      F (insert a (S \ A)) = G (insert a (S \ A)) → F S = G S) ∧
  (∀ S ⊆ X, k + 2 ≤ S.card → ¬ HasSplit S (F S) cut →
      ¬ HasSplit S (G S) cut → ∀ H, H = F ∨ H = G →
      (∃ f, DeckLaws S k (count (H S)) count cuts path (cards (H S)) f) ∧
      (∀ x ∈ S, (cards (H S) x).view = H (S.erase x)) ∧
      (∀ T ⊆ S, T.card = k + 1 → ∀ x ∈ S, x ∉ T →
        read (H S) T = inside (cards (H S) x) T))

/-- Ordinary restriction hypotheses on simple pieces. At low rank a
trinet implication suffices. Otherwise the inputs describe a common frame. -/
def SimpleInput {L V R : Type*} (X : Finset L) (k : ℕ)
    (F G : Finset L → V) (cut : V → Finset L → Prop) (count : V → ℕ)
    (read : V → Finset L → R) : Prop :=
  ∀ S ⊆ X, k + 2 ≤ S.card → ¬ HasSplit S (F S) cut → ¬ HasSplit S (G S) cut →
    (∀ U ⊆ S, ∀ T ⊆ U, 2 ≤ T.card → read (F S) U = read (G S) U →
      read (F S) T = read (G S) T) ∧
    (max (count (F S)) (count (G S)) ≤ 2 → Agree S 3 (read (F S)) (read (G S)) →
      F S = G S) ∧
    (2 < max (count (F S)) (count (G S)) →
      Agree S (k + 1) (read (F S)) (read (G S)) →
      FrameLaws S k True (fun T => read (F S) T = read (G S) T) (F S = G S))

end OutgroupRestriction
