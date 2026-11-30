import Mathlib

/-!
Exact generator-on-observables formulation of alphabet coarsening for a neutral
boundary-mutation PoMo. A polymorphic population is presented by its ordered
allele pair and the number of copies of its second allele. Reversed presentations
denote the same physical population; the theorem quantifies over presentations,
which does not change the equality-of-projected-rows criterion.

The `drift` argument is the common action of the interior dynamics on the observed
population counts. The theorem works for every such action. Neutral Moran drift
is the intended instance, given explicitly in the paper. This is NOT an
assumption that mutation rows are lumpable.
-/
namespace PoMoCoarsening

abbrev Observation (B : Type*) := B ⊕ (B → ℕ)
abbrev State (A : Type*) (N : ℕ) := A ⊕ (A × A × Fin (N - 1))

def counts {B : Type*} [DecidableEq B] (N : ℕ) (c d : B) (i : ℕ) : B → ℕ :=
  fun z => (if z = c then N - i else 0) + (if z = d then i else 0)

def mutationObservation {B : Type*} [DecidableEq B]
    (N : ℕ) (c d : B) : Observation B :=
  if c = d then Sum.inl c else Sum.inr (counts N c d 1)

def valid {A : Type*} (q : A → A → ℝ) {N : ℕ} : State A N → Prop
  | Sum.inl _ => True
  | Sum.inr (a, b, _) => a ≠ b ∧ 0 < q a b

def observe {A B : Type*} [DecidableEq B] (f : A → B) {N : ℕ} :
    State A N → Observation B
  | Sum.inl a => Sum.inl (f a)
  | Sum.inr (a, b, i) =>
      if f a = f b then Sum.inl (f a)
      else Sum.inr (counts N (f a) (f b) (i.val + 1))

def aggregateRate {A B : Type*} [Fintype A] [DecidableEq B]
    (q : A → A → ℝ) (f : A → B) (a : A) (d : B) : ℝ :=
  ∑ b, if f b = d then q a b else 0

def boundaryAction {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (q : A → A → ℝ) (f : A → B) (N : ℕ) (a : A)
    (φ : Observation B → ℝ) : ℝ :=
  (N : ℝ) * ∑ d, aggregateRate q f a d *
    (φ (mutationObservation N (f a) d) - φ (Sum.inl (f a)))

def action {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (q : A → A → ℝ) (f : A → B) (N : ℕ)
    (drift : (B → ℕ) → (Observation B → ℝ) → ℝ) :
    State A N → (Observation B → ℝ) → ℝ
  | Sum.inl a, φ => boundaryAction q f N a φ
  | Sum.inr (a, b, i), φ =>
      if f a = f b then 0 else drift (counts N (f a) (f b) (i.val + 1)) φ

def Lumpable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (q : A → A → ℝ) (f : A → B) (N : ℕ)
    (drift : (B → ℕ) → (Observation B → ℝ) → ℝ) : Prop :=
  ∀ x y : State A N, valid q x → valid q y → observe f x = observe f y →
    ∀ φ, action q f N drift x φ = action q f N drift y φ

def MutationLumpable {A B : Type*} [Fintype A] [DecidableEq B]
    (q : A → A → ℝ) (f : A → B) : Prop :=
  ∀ a b, f a = f b → ∀ d, d ≠ f a → aggregateRate q f a d = aggregateRate q f b d

def InternalClosed {A B : Type*} [Fintype A] [DecidableEq B]
    (q : A → A → ℝ) (f : A → B) : Prop :=
  ∀ a b, a ≠ b → 0 < q a b → f a = f b →
    ∀ x, f x = f a → ∀ d, d ≠ f a → aggregateRate q f x d = 0

def OpenBlocks {A B : Type*} [Fintype A] [DecidableEq B]
    (q : A → A → ℝ) (f : A → B) : Prop :=
  ∀ a, ∃ x d, f x = f a ∧ d ≠ f a ∧ 0 < aggregateRate q f x d

def NoInternal {A B : Type*} (q : A → A → ℝ) (f : A → B) : Prop :=
  ∀ a b, a ≠ b → 0 < q a b → f a ≠ f b

def exampleQ (ε : ℝ) (a b : Fin 3) : ℝ := if a = b then 0 else ε
def exampleMap (a : Fin 3) : Bool := decide (a.val = 2)

end PoMoCoarsening
