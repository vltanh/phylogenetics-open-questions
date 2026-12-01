module
public import Mathlib
public section

namespace ModeLoss
open scoped BigOperators

def Probability {Y : Type*} [Fintype Y] (p : Y → ℝ) : Prop :=
  (∀ y, 0 ≤ p y) ∧ ∑ y, p y = 1

def Mode {Y : Type*} (p : Y → ℝ) (i : Y) : Prop := ∀ y, p y ≤ p i

noncomputable def risk {A Y : Type*} [Fintype Y]
    (L : A → Y → ℝ) (p : Y → ℝ) (a : A) : ℝ := ∑ y, p y * L a y

def Preserves {Y U : Type*} [Fintype Y] (L : Sum Y U → Y → ℝ) : Prop :=
  ∀ p, Probability p → ∀ i, Mode p i → ∀ a, risk L p (.inl i) ≤ risk L p a

def BlockBudget {Y U : Type*} [Fintype Y] [DecidableEq Y]
    (L : Sum Y U → Y → ℝ) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧
    (∀ i y, L (.inl i) y = L (.inl y) y + (if i = y then 0 else c)) ∧
    (∀ u, (∑ y, max 0 (c + L (.inl y) y - L (.inr u) y)) ≤ c)

abbrev Sides (n : ℕ) := Finset (Finset (Fin (n-1)))

def Tree {n : ℕ} (T : Sides n) : Prop :=
  (∀ C ∈ T, 2 ≤ C.card ∧ C ≠ Finset.univ) ∧
  ∀ C ∈ T, ∀ B ∈ T, C ⊆ B ∨ B ⊆ C ∨ Disjoint C B

def Resolved {n : ℕ} (T : Sides n) : Prop :=
  Tree (n := n) T ∧ T.card = n - 3

noncomputable def rfLoss {n : ℕ} (C : ℝ) (a y : Sides n) : ℝ :=
  min C (((a \ y).card : ℝ) + ((y \ a).card : ℝ))

def UniversalRF (n : ℕ) (C : ℝ) (binaryTruth binaryReport : Bool) : Prop :=
  ∀ p : Sides n → ℝ, Probability p →
    (∀ y, 0 < p y → (if binaryTruth then Resolved (n := n) y else Tree (n := n) y)) →
    ∀ i, Mode p i → ∀ a : Sides n,
      (if binaryReport then Resolved (n := n) a else Tree (n := n) a) →
      risk (rfLoss (n := n) C) p i ≤ risk (rfLoss (n := n) C) p a

def HasMargin {Y : Type*} (p : Y → ℝ) (i : Y) (g : ℝ) : Prop :=
  ∀ j, j ≠ i → p j + g ≤ p i

noncomputable def witness {Y : Type*} [DecidableEq Y]
    (g : ℝ) (i : Y) (S : Finset Y) (y : Y) : ℝ :=
  (if y = i then g else 0) + (if y ∈ S then (1-g) / (S.card : ℝ) else 0)

end ModeLoss

namespace ModeLossChallenge
open ModeLoss
open scoped BigOperators

theorem lossCriterion {Y U : Type*} [Fintype Y] [Fintype U] [DecidableEq Y]
    (hY : 2 ≤ Fintype.card Y) (L : Sum Y U → Y → ℝ) :
    Preserves L ↔ BlockBudget L := by
  sorry

theorem randomDomination {Y : Type*} [Fintype Y] [Nonempty Y]
    (h ell : Y → ℝ) (c : ℝ) (hc : 0 < c) :
    (∑ y, max 0 (c + h y - ell y)) ≤ c ↔
    ∃ q : Y → ℝ, Probability q ∧ ∀ y, h y + c * (1 - q y) ≤ ell y := by
  sorry

theorem rfPolytomies (n : ℕ) (hn : 4 ≤ n) (C : ℝ) (hC : 0 < C) :
    UniversalRF n C true false ↔ C ≤ (3 : ℝ)/2 := by
  sorry

theorem rfSquare (n : ℕ) (hn : 4 ≤ n) (C : ℝ) (hC : 0 < C) :
    (UniversalRF n C false false ↔ C ≤ 1) ∧
    (UniversalRF n C true true ↔ n = 4 ∨ C ≤ 2) := by
  sorry

theorem extremalWitness {Y : Type*} [Fintype Y] [DecidableEq Y]
    (i : Y) (e : Y → ℝ) (g : ℝ) (hg : 0 ≤ g) (hg' : g ≤ 1) :
    ∃ S : Finset Y, i ∈ S ∧ Probability (witness g i S) ∧
      HasMargin (witness g i S) i g ∧
      ∀ p : Y → ℝ, Probability p → HasMargin p i g →
        (∑ y, p y * e y) ≤ ∑ y, witness g i S y * e y := by
  sorry

end ModeLossChallenge
