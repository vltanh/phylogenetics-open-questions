module
public import Mathlib
@[expose] public noncomputable section

open scoped BigOperators

namespace LCSThreshold

abbrev Word (n : ℕ) := Fin n → Bool
abbrev WordPair (n : ℕ) := Word n × Word n
abbrev Sample (n m : ℕ) := Fin m → WordPair n

noncomputable def lcs {n : ℕ} (x y : Word n) : ℕ := by
  classical
  exact ((Finset.range (n + 1)).filter fun k =>
    ∃ w : Word k,
      (List.ofFn w).Sublist (List.ofFn x) ∧
      (List.ofFn w).Sublist (List.ofFn y)).sup id

noncomputable def expectedLcs (n : ℕ) : ℝ :=
  (∑ xy : WordPair n, (lcs xy.1 xy.2 : ℝ)) /
    (Fintype.card (WordPair n) : ℝ)

noncomputable def normalizedExpectation (n : ℕ) : ℝ :=
  expectedLcs n / (n : ℝ)

noncomputable def lcsConstant : ℝ :=
  sSup (Set.range fun n : ℕ => normalizedExpectation (n + 1))

noncomputable def uniformProbability {α : Type} [Fintype α] (p : α → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter p).card : ℝ) / (Fintype.card α : ℝ)

noncomputable def optimalScore {n m : ℕ} (a : Sample n m) : ℝ :=
  (∑ i : Fin m, (lcs (a i).1 (a i).2 : ℝ)) / ((n : ℝ) * (m : ℝ))

def oneBitApart {n : ℕ} (x y : Word n) : Prop :=
  ∃ atBit : Fin n, ∀ i : Fin n, i ≠ atBit → x i = y i

def avg {α : Type} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ i, f i) / (Fintype.card α : ℝ)

end LCSThreshold
