import PatternPruning.Defs

set_option autoImplicit false

namespace PatternPruning

noncomputable def sumTerms (n : ℕ) (terms : List (ℝ × Vec n)) : Vec n :=
  (terms.map (fun a => a.1 • a.2)).sum

/-- The uncompressed inverse-Fourier expansion: four choices at every leaf,
the actual population semigroup on edges, and charge union at divergences. -/
noncomputable def expansion (n : ℕ) : Tree → List (ℝ × Vec n)
  | .leaf x => List.ofFn (fun g : Fin 4 => (walsh g x / 4, basisCharge n g))
  | .fork l r => (expansion n l).flatMap fun a => (expansion n r).map fun b =>
      (a.1*b.1, convolve n a.2 b.2)
  | .edge c r t child => (expansion n child).map fun a => (a.1, evolve n c r t a.2)

theorem convolve_add_left (n : ℕ) (u v w : Vec n) :
    convolve n (u+v) w = convolve n u w + convolve n v w := by
  funext z
  simp only [convolve, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  split_ifs <;> ring

theorem convolve_add_right (n : ℕ) (u v w : Vec n) :
    convolve n u (v+w) = convolve n u v + convolve n u w := by
  funext z
  simp only [convolve, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  split_ifs <;> ring

theorem convolve_smul_left (n : ℕ) (a : ℝ) (u v : Vec n) :
    convolve n (a • u) v = a • convolve n u v := by
  funext z
  simp only [convolve, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  split_ifs <;> ring

theorem convolve_smul_right (n : ℕ) (a : ℝ) (u v : Vec n) :
    convolve n u (a • v) = a • convolve n u v := by
  funext z
  simp only [convolve, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  split_ifs <;> ring

@[simp] theorem convolve_zero_left (n : ℕ) (v : Vec n) : convolve n 0 v = 0 := by
  funext z
  simp [convolve]

@[simp] theorem convolve_zero_right (n : ℕ) (v : Vec n) : convolve n v 0 = 0 := by
  funext z
  simp [convolve]

@[simp] theorem sumTerms_nil (n : ℕ) : sumTerms n [] = 0 := rfl

@[simp] theorem sumTerms_cons (n : ℕ) (a : ℝ × Vec n) (l : List (ℝ × Vec n)) :
    sumTerms n (a :: l) = a.1 • a.2 + sumTerms n l := by
  simp [sumTerms]

theorem sumTerms_append (n : ℕ) (l r : List (ℝ × Vec n)) :
    sumTerms n (l ++ r) = sumTerms n l + sumTerms n r := by
  simp [sumTerms, List.map_append, List.sum_append]

theorem sumTerms_edge (n : ℕ) (L : Vec n →ₗ[ℝ] Vec n) (l : List (ℝ × Vec n)) :
    sumTerms n (l.map fun a => (a.1, L a.2)) = L (sumTerms n l) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem sumTerms_fixed_fork (n : ℕ) (a : ℝ × Vec n) (l : List (ℝ × Vec n)) :
    sumTerms n (l.map fun b => (a.1*b.1, convolve n a.2 b.2)) =
      convolve n (a.1 • a.2) (sumTerms n l) := by
  induction l with
  | nil => simp
  | cons b l ih =>
      simp only [List.map_cons, sumTerms_cons, ih, convolve_add_right,
        convolve_smul_left, convolve_smul_right, smul_smul, mul_comm]

theorem sumTerms_fork (n : ℕ) (l r : List (ℝ × Vec n)) :
    sumTerms n (l.flatMap fun a => r.map fun b => (a.1*b.1, convolve n a.2 b.2)) =
      convolve n (sumTerms n l) (sumTerms n r) := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.flatMap_cons, sumTerms_append, sumTerms_fixed_fork, ih,
        sumTerms_cons, convolve_add_left]

/-- Pruning computes the entire inverse-Fourier sum without expanding its
exponentially many leaf-charge assignments. -/
theorem prune_eq_expansion (n : ℕ) (T : Tree) :
    prune n T = sumTerms n (expansion n T) := by
  induction T with
  | leaf x => simp [prune, expansion, sumTerms, observation, List.map_ofFn, List.sum_ofFn, Fin.sum_univ_succ]
  | fork l r hl hr => rw [prune, hl, hr, expansion, sumTerms_fork]
  | edge c r t child h => rw [prune, h, expansion, sumTerms_edge]

theorem rootEvaluation_sumTerms (n : ℕ) (c r : ℝ) (l : List (ℝ × Vec n)) :
    rootEvaluation n c r (sumTerms n l) =
      (l.map fun a => a.1 * rootEvaluation n c r a.2).sum := by
  induction l with
  | nil => simp [rootEvaluation]
  | cons a l ih =>
      simp only [sumTerms_cons, List.map_cons, List.sum_cons]
      rw [← ih]
      simp only [rootEvaluation, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        add_mul, Finset.sum_add_distrib, mul_assoc, Finset.mul_sum]

theorem site_probability_eq_expansion (n : ℕ) (c r : ℝ) (T : Tree) :
    rootEvaluation n c r (prune n T) =
      ((expansion n T).map fun a => a.1 * rootEvaluation n c r a.2).sum := by
  rw [prune_eq_expansion, rootEvaluation_sumTerms]

theorem flatMap_map_length {α β γ : Type*} (l : List α) (r : List β) (f : α → β → γ) :
    (l.flatMap fun a => r.map (f a)).length = l.length*r.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Nat.succ_mul, Nat.add_comm]

theorem expansion_length (n : ℕ) (T : Tree) :
    (expansion n T).length = 4^(leafCount T) := by
  induction T with
  | leaf x => simp [expansion, leafCount]
  | fork l r hl hr => rw [expansion, flatMap_map_length, hl, hr, leafCount, pow_add]
  | edge c r t child h => simpa [expansion, leafCount] using h

end PatternPruning
