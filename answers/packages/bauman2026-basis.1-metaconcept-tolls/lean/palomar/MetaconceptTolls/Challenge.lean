import MetaconceptTolls.Model

namespace MetaconceptTolls

theorem telescope_size_potential (h : ℕ → ℝ) (zeroLeaf : h 1 = 0) (T : Tree) :
    daughterScore (sizePotential h) T = h (size T) := by
  sorry

theorem fixed_size_kernel (n : ℕ) (positive : 1 ≤ n) (toll : ℕ → ℕ → ℝ) :
    (∀ T, size T = n → daughterScore toll T = daughterScore toll (comb n)) ↔
    ∃ h : ℕ → ℝ, h 1 = 0 ∧
      ∀ a b, 1 ≤ a → a ≤ b → a+b ≤ n → toll a b = sizePotential h a b := by
  sorry

theorem padded_fork_unit_contrast (n a b u v : ℕ)
    (left : 2 ≤ a) (ordered : a ≤ b) (_fits : a+b ≤ n)
    (observed : 2 ≤ u) (_orderedObserved : u ≤ v) :
    daughterCounts (u,v) (pad (Tree.node (comb a) (comb b)) (n-(a+b))) =
      if (u,v) = (a,b) then 1 else 0 := by
  sorry

theorem quadratic_colless_clade_formula (T : Tree) :
    balanceScore (fun d => (d : ℝ)^2) T =
      cladeScore (fun s => (s : ℝ)^2) T - 2 * (size T : ℝ)^2 + 2 * (size T : ℝ) := by
  sorry

theorem fixed_size_metaconcept_intersection (n : ℕ) (atLeastFive : 5 ≤ n) (g : ℕ → ℝ) :
    cladeRepresentable n g ↔
      ∃ A B C E : ℝ, ∀ d ≤ n-2,
        g d = polynomial A B C d + if d = n-2 then E else 0 := by
  sorry

theorem fixed_size_coefficients_unique {n : ℕ} (hn : 5 ≤ n) (g : ℕ → ℝ)
    (A B C E A' B' C' E' : ℝ)
    (first : ∀ d ≤ n-2, g d = polynomial A B C d + if d = n-2 then E else 0)
    (second : ∀ d ≤ n-2, g d = polynomial A' B' C' d + if d = n-2 then E' else 0) :
    A = A' ∧ B = B' ∧ C = C' ∧ E = E' := by
  sorry

theorem small_metaconcepts_representable (n : ℕ) (hn : n ≤ 4) (g : ℕ → ℝ) :
    cladeRepresentable n g := by
  sorry

theorem all_sizes_metaconcept_intersection (g : ℕ → ℝ) :
    (∀ n, 1 ≤ n → cladeRepresentable n g) ↔
      ∃ A B C : ℝ, ∀ d, g d = polynomial A B C d := by
  sorry

theorem universal_clade_toll_without_size_correction (g : ℕ → ℝ) :
    (∃ k, ∀ T, balanceScore g T = cladeScore k T) ↔
      ∃ B C : ℝ, ∀ d, g d = B * paritySign d + C := by
  sorry

end MetaconceptTolls
