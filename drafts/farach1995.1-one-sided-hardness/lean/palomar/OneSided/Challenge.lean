import Mathlib

namespace OneSidedChallenge

structure TreeDistance (A : Type*) where
  d : A → A → ℝ
  nonneg : ∀ a b, 0 ≤ d a b
  symm : ∀ a b, d a b = d b a
  diag : ∀ a, d a a = 0
  triangle : ∀ a b c, d a c ≤ d a b + d b c
  four : ∀ a b c e, d a b + d c e ≤ max (d a c + d b e) (d a e + d b c)

structure Bounds {A V C : Type*} (D : TreeDistance A) (v : A)
    (h : V → A) (x : V → Bool → A) (c : C → Fin 3 → A)
    (L : C → Fin 3 → V × Bool) (δ : ℝ) : Prop where
  opposite : ∀ i, 20 ≤ D.d (x i false) (x i true)
  own : ∀ i b, D.d (h i) (x i b) ≤ 10 + δ
  rootLit : ∀ i b, D.d v (x i b) ≤ 11 + δ
  hubs : ∀ i j, i ≠ j → 2 ≤ D.d (h i) (h j)
  clauseUpper : ∀ j k l, k ≠ l →
    D.d (c j k) (x (L j l).1 (L j l).2) ≤ 11 + δ
  clauseLower : ∀ j k l, k ≠ l → 2 ≤ D.d (c j k) (c j l)

def Satisfies {V C : Type*} (L : C → Fin 3 → V × Bool) (f : V → Bool) : Prop :=
  ∀ j, ∃ k, (L j k).2 ≠ f (L j k).1


theorem gap_soundness {A V C : Type*} (D : TreeDistance A) (v : A)
    (h : V → A) (x : V → Bool → A) (c : C → Fin 3 → A)
    (L : C → Fin 3 → V × Bool) (δ : ℝ)
    (δ0 : 0 ≤ δ) (δsmall : δ < 1/12)
    (other : ∀ i : V, ∃ j, i ≠ j)
    (distinct : ∀ j k l, k ≠ l → (L j k).1 ≠ (L j l).1)
    (B : Bounds D v h x c L δ) : ∃ f : V → Bool, Satisfies L f := by sorry

theorem interval_shift (m t e : ℝ) (he : 0 ≤ e)
    (hl : m - e ≤ t) (hu : t ≤ m + e) :
    m ≤ t + e ∧ t + e ≤ m + 2*e := by sorry

end OneSidedChallenge
