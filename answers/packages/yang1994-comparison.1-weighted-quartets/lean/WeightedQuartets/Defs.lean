import Mathlib

open scoped BigOperators

namespace WeightedQuartets

noncomputable section

abbrev Site (k : ℕ) := Fin 4 → Fin k
abbrev Split := Fin 3

def order : Split → Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![0, 2, 1, 3], ![0, 3, 1, 2]]

def arranged {A : Type*} (x : Fin 4 → A) (s : Split) : Fin 4 → A := x ∘ order s

structure RateClass (k : ℕ) where
  pi : Fin k → ℝ
  pendant : ℝ
  internal : ℝ

structure Mixture (m k : ℕ) where
  classes : Fin m → RateClass k
  mass : Fin m → ℝ

namespace Mixture

def Valid {m k : ℕ} (μ : Mixture m k) : Prop :=
  (∀ c, 0 ≤ μ.mass c) ∧ (∑ c, μ.mass c) = 1 ∧
  (∀ c, 0 < μ.mass c →
    (∀ a, 0 < (μ.classes c).pi a) ∧ (∑ a, (μ.classes c).pi a) = 1 ∧
    (μ.classes c).pendant ∈ Set.Icc 0 1 ∧ (μ.classes c).internal ∈ Set.Icc 0 1) ∧
  ∃ c, 0 < μ.mass c ∧
    (μ.classes c).pendant ∈ Set.Ioo 0 1 ∧ (μ.classes c).internal ∈ Set.Ioo 0 1

def Uniform {m k : ℕ} (μ : Mixture m k) : Prop :=
  ∀ c a, (μ.classes c).pi a = 1 / (k : ℝ)

end Mixture

def kernel {k : ℕ} (π : Fin k → ℝ) (r : ℝ) (a b : Fin k) : ℝ :=
  (if a = b then r else 0) + (1 - r) * π b

def joint {k : ℕ} (c : RateClass k) (u v : Fin k) : ℝ :=
  (1 - c.pendant ^ 2) * c.pi u * c.pi v + if u = v then c.pendant ^ 2 * c.pi u else 0

def star {k : ℕ} (c : RateClass k) (x : Site k) : ℝ :=
  ∑ a, c.pi a * ∏ i, kernel c.pi c.pendant a (x i)

def pruning {k : ℕ} (c : RateClass k) (x : Site k) (s : Split) : ℝ :=
  let y := arranged x s
  ∑ a, ∑ b, c.pi a * kernel c.pi c.internal a b *
    kernel c.pi c.pendant a (y 0) * kernel c.pi c.pendant a (y 1) *
    kernel c.pi c.pendant b (y 2) * kernel c.pi c.pendant b (y 3)

def likelihood {m k : ℕ} (μ : Mixture m k) (x : Site k) (s : Split) : ℝ :=
  ∑ c, μ.mass c * pruning (μ.classes c) x s

inductive Shape where
  | constant | triple | twoPairs | onePair | allDistinct
  deriving DecidableEq

def countState {k : ℕ} (x : Site k) (a : Fin k) : ℕ :=
  (Finset.univ.filter (fun i : Fin 4 => x i = a)).card

def shape {k : ℕ} (x : Site k) : Shape := by
  classical
  exact let states := (Finset.univ.image x).card
    if states = 1 then .constant
    else if states = 2 then
      if ∃ a, countState x a = 3 then .triple else .twoPairs
    else if states = 3 then .onePair else .allDistinct

def supportedShape (t : Shape) : Prop := t = .twoPairs ∨ t = .onePair

def «matches» {k : ℕ} (x : Site k) (s : Split) : Prop :=
  let y := arranged x s
  y 0 = y 1 ∨ y 2 = y 3

def preferred {k : ℕ} (x : Site k) : Split := by
  classical
  exact if «matches» x 0 then 0 else if «matches» x 1 then 1 else 2

def recoded {k : ℕ} (x : Site k) : Fin 4 → Fin 2 :=
  fun i => if countState x (x i) = 2 then 1 else 0

/-- Sum of the two cherry scores and the Fitch intersection test. -/
def fitchLength {A : Type*} [DecidableEq A] (x : Fin 4 → A) (s : Split) : ℕ :=
  let y := arranged x s
  (if y 0 = y 1 then 0 else 1) + (if y 2 = y 3 then 0 else 1) +
    (if y 0 = y 2 ∨ y 0 = y 3 ∨ y 1 = y 2 ∨ y 1 = y 3 then 0 else 1)

def weightedLength {k : ℕ} (x : Site k) (s : Split) : ℕ :=
  if shape x = .onePair then fitchLength (recoded x) s else fitchLength x s

def base {m k : ℕ} (μ : Mixture m k) (x : Site k) : ℝ := by
  classical
  exact if supportedShape (shape x) then likelihood μ x (preferred x + 1) else likelihood μ x 0

def weight {m k : ℕ} (μ : Mixture m k) (x : Site k) : ℝ := by
  classical
  exact if supportedShape (shape x) then Real.log (likelihood μ x (preferred x) / base μ x) else 0

def uniformBase (k r z : ℝ) (twoPairs : Bool) : ℝ :=
  let α := (1 + (k - 1) * r) / k
  let β := (1 - r) / k
  let offDiagonal := (1 - r ^ 2) / k ^ 2
  let star := if twoPairs then (2 * α ^ 2 * β ^ 2 + (k - 2) * β ^ 4) / k
      else (α ^ 2 * β ^ 2 + 2 * α * β ^ 3 + (k - 3) * β ^ 4) / k
  z * star + (1 - z) * offDiagonal ^ 2

def uniformGain (k r z : ℝ) (twoPairs : Bool) : ℝ :=
  let offDiagonal := (1 - r ^ 2) / k ^ 2
  let excess := r ^ 2 / k
  (1 - z) * excess * (if twoPairs then 2 * offDiagonal + excess else offDiagonal)

def uniformWeight {m k : ℕ} (μ : Mixture m k) (twoPairs : Bool) : ℝ :=
  let B := ∑ j, μ.mass j * uniformBase k (μ.classes j).pendant (μ.classes j).internal twoPairs
  let G := ∑ j, μ.mass j * uniformGain k (μ.classes j).pendant (μ.classes j).internal twoPairs
  Real.log (1 + G / B)

def oneUniform (k : ℕ) (r z : ℝ) : Mixture 1 k :=
  ⟨fun _ => ⟨fun _ => 1 / (k : ℝ), r, z⟩, fun _ => 1⟩

def rateWeight (k : ℕ) (a b : ℝ) (twoPairs : Bool) (t : ℝ) : ℝ :=
  uniformWeight (oneUniform k (Real.exp (-a * t)) (Real.exp (-b * t))) twoPairs

end
end WeightedQuartets
