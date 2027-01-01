module

public import ContinuousLikelihood.Defs

/-! Independent random choices generate a leaf observation. Each edge of a Markov tree
uses one choice for each possible parent state. The map from choices to the pattern is
fixed by the topology. The marginal conditions use the two sides of a split. -/

@[expose] public noncomputable section

namespace ContinuousLikelihood

open Classical

variable {n r j k : ℕ} {ι : Type} {Ω : Type}

abbrev Pattern (n r : ℕ) := Fin n → Fin r
abbrev Draws (j r : ℕ) := Fin j → Fin r
abbrev Rows (j r : ℕ) := Fin j → Law (Fin r)
abbrev Side (n : ℕ) := Set (Fin n)
abbrev Sides (n : ℕ) := Set (Side n)
abbrev Link (n : ℕ) := Fin n → Fin n → Prop

def stochastic (u : Rows j r) : Prop :=
  ∀ i, ProbabilityLaw (u i)

def output [DecidableEq Ω] (d : Draws j r → Ω) (u : Rows j r) : Law Ω :=
  fun x => ∑ z, if d z = x then ∏ i, u i (z i) else 0

def family [DecidableEq Ω] (d : ι → Draws j r → Ω) (bad : ι → Prop) : Set (Law Ω) :=
  {q | ∃ t, bad t ∧ ∃ u, stochastic u ∧ q = output (d t) u}

def scale (j r m : ℕ) : ℝ := (j : ℝ) * r / m

def budget (c j r m : ℕ) : ℕ := c * (m + 1) ^ (j * r)

def compatible (S : Sides n) : Prop :=
  (∀ A ∈ S, Aᶜ ∈ S) ∧
  ∀ A ∈ S, ∀ B ∈ S, (A ∩ B).Nonempty → (Aᶜ ∩ Bᶜ).Nonempty → A ⊆ B ∨ B ⊆ A

def linked (A : Side n) (E : Link n) : Prop :=
  ∀ B : Side n, (A ∩ B).Nonempty → ¬ A ⊆ B →
    ∃ x ∈ A, ∃ y ∈ A, x ∈ B ∧ y ∉ B ∧ E x y

def displays (S : Sides n) (a b c d : Fin n) : Prop :=
  ∃ A ∈ S, a ∈ A ∧ b ∈ A ∧ c ∉ A ∧ d ∉ A

abbrev Table (r : ℕ) := Matrix (Fin r) (Fin r) ℝ

def joint (p : Law (Pattern n r)) (a b : Fin n) : Table r :=
  fun i l => ∑ x, if x a = i ∧ x b = l then p x else 0

def mag (p : Law (Pattern n r)) (a b : Fin n) : ℝ :=
  |(joint p a b).det|

def crosses (p : Law (Pattern n r)) (a b c d : Fin n) : Prop :=
  ∃ X Y Z W M : Table r,
    joint p a b = X * M * Y ∧ joint p c d = Z * M * W ∧
    joint p a d = X * M * W ∧ joint p c b = Z * M * Y

def quartetLaw (S : Sides n) (p : Law (Pattern n r)) : Prop :=
  ∀ a b c d, a ≠ b → c ≠ d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    ¬ displays S a b c d → crosses p a b c d ∨ crosses p a b d c

def arms (p : Law (Pattern n r)) (s u : ℝ) (a b c d : Fin n) : Prop :=
  ∃ A B C D : ℝ, s ≤ A ∧ s ≤ B ∧ s ≤ C ∧ s ≤ D ∧
    mag p a b = A * B ∧ mag p c d = C * D ∧
    mag p a c ≤ u * (A * C) ∧ mag p a d ≤ u * (A * D) ∧
    mag p b c ≤ u * (B * C) ∧ mag p b d ≤ u * (B * D)

def shortPairs (p : Law (Pattern n r)) (s u : ℝ) (A : Side n) : Prop :=
  ∃ E F : Link n, linked A E ∧ linked Aᶜ F ∧
    ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ Aᶜ, ∀ d ∈ Aᶜ,
      a ≠ b → c ≠ d → E a b → F c d → arms p s u a b c d

def internal (A : Side n) : Prop :=
  (∃ a ∈ A, ∃ b ∈ A, a ≠ b) ∧ (∃ c ∈ Aᶜ, ∃ d ∈ Aᶜ, c ≠ d)

def gap (s u : ℝ) := s ^ 2 * (1 - u) / 4

def score (M : Set (Law Ω)) (x : Fin k → Ω) : ℝ :=
  sSup (Set.range fun q : M => likelihood q.1 x)

def pool (L : ι → Set (Law Ω)) : Set (Law Ω) := {q | ∃ t, q ∈ L t}

def near (L : ι → Set (Law Ω)) (W : ℝ) (x : Fin k → Ω) (t : ι) : Prop :=
  (L t).Nonempty ∧ Real.exp (-W) * score (pool L) x ≤ score (L t) x

def accepted (L : ι → Set (Law Ω)) (T : ι → Sides n) (W : ℝ) (x : Fin k → Ω) : Sides n :=
  {A | ∀ t, near L W x t → A ∈ T t}

def failure (L : ι → Set (Law Ω)) (T : ι → Sides n) (t₀ : ι) (R : Sides n)
    (W : ℝ) (k : ℕ) : Set (Fin k → Ω) :=
  {x | ¬ near L W x t₀ ∨ ¬ R ⊆ accepted L T W x}

end ContinuousLikelihood
