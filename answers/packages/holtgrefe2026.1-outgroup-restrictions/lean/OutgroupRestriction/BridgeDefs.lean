module

public import OutgroupRestriction.ProfileDefs

set_option autoImplicit false

@[expose] public section

namespace OutgroupRestriction

/-- The rooted graph inputs of the reduction. Each simple card is subject
to the loss and protection conditions, and a cut cluster can be grafted back. -/
def RootedInputs {L V : Type*} [DecidableEq L] (X : Finset L) (k : ℕ)
    (F G : Finset L → V) (cut : V → Finset L → Prop)
    (count : V → ℕ) (probe : Card L V → L → Finset L)
    (cards : V → L → Card L V) : Prop :=
  (∀ S ⊆ X, k + 2 ≤ S.card → CutTest S F cut ∧ CutTest S G cut) ∧
  (∀ S ⊆ X, ∀ A ⊂ S, 2 ≤ A.card → ∀ a ∈ A,
    cut (F S) A → cut (G S) A → F A = G A →
    F (insert a (S \ A)) = G (insert a (S \ A)) → F S = G S) ∧
  (∀ S ⊆ X, k + 2 ≤ S.card → ¬ HasSplit S (F S) cut →
    ¬ HasSplit S (G S) cut → SimpleCards S k count probe cards F ∧
      SimpleCards S k count probe cards G)

/-- Ordinary deletion encoding on simple rooted pieces. Equality of ordinary
deletions implies equality of their ordinary restrictions of arity `k+1`. -/
def OrdinaryEncoding {L V : Type*} (X : Finset L) (k : ℕ) (F G : Finset L → V)
    (cut : V → Finset L → Prop) (cards : V → L → Card L V) : Prop :=
  ∀ S ⊆ X, k + 2 ≤ S.card → ¬ HasSplit S (F S) cut →
    ¬ HasSplit S (G S) cut →
    (∀ x ∈ S, cards (F S) x = cards (G S) x) → F S = G S

/-- Ordinary restrictions can be read inside any ordinary deletion retaining
their labels. -/
def OrdinaryNesting {L V R : Type*} (X : Finset L) (k : ℕ) (F G : Finset L → V)
    (cut : V → Finset L → Prop) (cards : V → L → Card L V)
    (read : V → Finset L → R) (inside : Card L V → Finset L → R) : Prop :=
  ∀ S ⊆ X, k + 2 ≤ S.card → ¬ HasSplit S (F S) cut →
    ¬ HasSplit S (G S) cut → ∀ T ⊆ S, T.card = k + 1 → ∀ x ∈ S, x ∉ T →
    read (F S) T = inside (cards (F S) x) T ∧ read (G S) T = inside (cards (G S) x) T

/-- Encoding by ordinary rooted nets on exactly `k+1` labels for simple
pieces in the compared families. -/
def OrdinaryArity {L V R : Type*} (X : Finset L) (k : ℕ) (F G : Finset L → V)
    (cut : V → Finset L → Prop) (read : V → Finset L → R) : Prop :=
  ∀ S ⊆ X, k + 2 ≤ S.card → ¬ HasSplit S (F S) cut →
    ¬ HasSplit S (G S) cut →
    (∀ T ⊆ S, T.card = k + 1 → read (F S) T = read (G S) T) → F S = G S

end OutgroupRestriction
