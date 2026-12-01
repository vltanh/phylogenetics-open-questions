module

public import SplitTest.Defs

@[expose] public section

namespace SplitTest

theorem triangulation_product_nonnegative (q : ℕ → ℕ → ℝ)
    (hq : ∀ i j, 0 ≤ q i j) {i j : ℕ} (T : Triangulation i j) :
    0 ≤ T.product q := by
  induction T with
  | edge => simp [Triangulation.product]
  | @join i k j hik hkj L R ihL ihR =>
    exact mul_nonneg (hq i j) (mul_nonneg ihL ihR)

theorem bellman_product_upper (q D : ℕ → ℕ → ℝ)
    (hq : ∀ i j, 0 ≤ q i j) (hD : ∀ i j, 0 ≤ D i j)
    (hupper : BellmanUpper q D) {i j : ℕ} (T : Triangulation i j) :
    T.product q ≤ D i j := by
  induction T with
  | edge i => simp [Triangulation.product, hupper.1 i]
  | @join i k j hik hkj L R ihL ihR =>
    calc
      q i j * (L.product q * R.product q) ≤ q i j * (D i k * D k j) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul ihL ihR (triangulation_product_nonnegative q hq R) (hD i k))
          (hq i j)
      _ ≤ D i j := hupper.2 i k j hik hkj

theorem bellman_product_attains (q D : ℕ → ℕ → ℝ)
    (hupper : BellmanUpper q D) (hattains : BellmanAttains q D)
    {i j : ℕ} (hij : i < j) :
    ∃ T : Triangulation i j, T.product q = D i j := by
  have aux : ∀ l i j, j - i = l → i < j →
      ∃ T : Triangulation i j, T.product q = D i j := by
    intro l
    induction l using Nat.strong_induction_on with
    | ind l ih =>
      intro i j hlen hij
      by_cases he : j = i + 1
      · subst j
        exact ⟨Triangulation.edge i, by simp [Triangulation.product, hupper.1 i]⟩
      · have hgap : i + 1 < j := by omega
        obtain ⟨k, hik, hkj, hval⟩ := hattains i j hgap
        have hleft : k - i < l := by omega
        have hright : j - k < l := by omega
        obtain ⟨L, hL⟩ := ih (k - i) hleft i k rfl hik
        obtain ⟨R, hR⟩ := ih (j - k) hright k j rfl hkj
        exact ⟨Triangulation.join hik hkj L R,
          by simp only [Triangulation.product, hL, hR]; exact hval.symm⟩
  exact aux (j - i) i j rfl hij

/-- Theorem 5: the product Bellman recurrence has precisely the optimal triangulation value. Formal part of `thm:bellman`. -/
theorem bellman_exact (q D : ℕ → ℕ → ℝ)
    (hq : ∀ i j, 0 ≤ q i j) (hD : ∀ i j, 0 ≤ D i j)
    (hupper : BellmanUpper q D) (hattains : BellmanAttains q D)
    {i j : ℕ} (hij : i < j) :
    IsGreatest {w : ℝ | ∃ T : Triangulation i j, T.product q = w} (D i j) := by
  refine ⟨bellman_product_attains q D hupper hattains hij, ?_⟩
  rintro w ⟨T, rfl⟩
  exact bellman_product_upper q D hq hD hupper T

end SplitTest
