import Mathlib

namespace CharacterGrowth

def UniqueMP {Tree : Type*} (score : Tree → ℕ) (T : Tree) : Prop :=
  ∀ U : Tree, U ≠ T → score T < score U

theorem row_bound {X Tree : Type*} [DecidableEq X] {k r : ℕ}
    (S : Finset X) (row : X → (Fin k → Fin r))
    (score : Tree → ℕ) (T : Tree) (swap : X → X → Tree → Tree)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → swap x y T ≠ T)
    (hinv : ∀ x y, row x = row y → score (swap x y T) = score T)
    (hu : UniqueMP score T) :
    S.card ≤ r ^ k := by
  sorry

theorem cherry_row_bound {X Tree : Type*} [DecidableEq X] {k r n c : ℕ}
    (S : Finset X) (row : X → (Fin k → Fin r))
    (score : Tree → ℕ) (T : Tree) (swap : X → X → Tree → Tree)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → swap x y T ≠ T)
    (hinv : ∀ x y, row x = row y → score (swap x y T) = score T)
    (hu : UniqueMP score T) (hcard : S.card = n - c) :
    n - c ≤ r ^ k := by
  sorry

theorem convex_budget {E Tree : Type*} [Fintype E] [DecidableEq E] {k : ℕ}
    (T : Tree) (alt : E → Tree) (P : Tree → Prop)
    (changes : Fin k → Finset E) (b : Fin k → ℕ)
    (halt : ∀ e, alt e ≠ T)
    (hpres : ∀ e, (∀ i, e ∉ changes i) → P (alt e))
    (hu : ∀ U, P U → U = T)
    (hb : ∀ i, (changes i).card ≤ b i) :
    Fintype.card E ≤ ∑ i, b i := by
  sorry

theorem uniform_convex_budget {E Tree : Type*} [Fintype E] [DecidableEq E]
    {k r n : ℕ} (T : Tree) (alt : E → Tree) (P : Tree → Prop)
    (changes : Fin k → Finset E)
    (halt : ∀ e, alt e ≠ T)
    (hpres : ∀ e, (∀ i, e ∉ changes i) → P (alt e))
    (hu : ∀ U, P U → U = T)
    (hb : ∀ i, (changes i).card ≤ r - 1)
    (hcard : Fintype.card E = n - 3) :
    n - 3 ≤ k * (r - 1) := by
  sorry

theorem split_defines {Tree Split : Type*} [DecidableEq Split]
    (splits : Tree → Finset Split) (hinj : Function.Injective splits)
    (hcard : ∀ U V : Tree, (splits U).card = (splits V).card)
    (T U : Tree) (h : splits T ⊆ splits U) : U = T := by
  sorry

end CharacterGrowth
