import NNIParsimony.Fitch
import NNIParsimony.Forests

set_option autoImplicit false

namespace NNIParsimony
open Polynomial

theorem nni_gap_coefficient (a b c d : BTree) (j : ℕ) :
    (nniGap a b c d).coeff (j + 2) =
      2 * coeffGap (forestPoly (pathSizes a b c d)) j := by
  rw [nni_gap_paths]
  have h : 2 * (X - X ^ 2) * forestPoly (pathSizes a b c d) =
      (2 : Poly) * (X * forestPoly (pathSizes a b c d) -
        X ^ 2 * forestPoly (pathSizes a b c d)) := by ring
  rw [h]
  simp only [coeff_ofNat_mul, coeff_sub, coeff_X_mul, coeff_X_pow_mul, coeffGap]

theorem nni_gap_zero (a b c d : BTree) : (nniGap a b c d).coeff 0 = 0 := by
  rw [nni_gap_paths]
  have h : 2 * (X - X ^ 2) * forestPoly (pathSizes a b c d) =
      (2 : Poly) * (X * forestPoly (pathSizes a b c d) -
        X ^ 2 * forestPoly (pathSizes a b c d)) := by ring
  rw [h]
  simp [coeff_mul]

theorem nni_gap_one (a b c d : BTree) : (nniGap a b c d).coeff 1 = 2 := by
  rw [nni_gap_paths]
  have h : 2 * (X - X ^ 2) * forestPoly (pathSizes a b c d) =
      (2 : Poly) * (X * forestPoly (pathSizes a b c d) -
        X ^ 2 * forestPoly (pathSizes a b c d)) := by ring
  rw [h]
  simp [coeff_X_pow_mul', forest_coeff_zero]

theorem path_size_bound (a b c d : BTree) :
    a.leaves + b.leaves + c.leaves + d.leaves ≤ (pathSizes a b c d).sum + 8 := by
  simp only [pathSizes, List.sum_cons, List.sum_nil]
  omega

theorem path_size_exact (a b c d : BTree) :
    a.leaves + b.leaves + c.leaves + d.leaves + singletonBranches a b c d =
      (pathSizes a b c d).sum + 8 := by
  have ha := leaves_positive a
  have hb := leaves_positive b
  have hc := leaves_positive c
  have hd := leaves_positive d
  simp only [pathSizes, List.sum_cons, List.sum_nil, singletonBranches]
  split_ifs <;> omega

theorem nni_positive_of_core_size (a b c d : BTree) (j : ℕ)
    (hn : 3 * j + 1 ≤ (pathSizes a b c d).sum) :
    0 < (nniGap a b c d).coeff (j + 2) := by
  rw [nni_gap_coefficient]
  have h : 0 < coeffGap (forestPoly (pathSizes a b c d)) j :=
    sub_pos.mpr (forest_coeff_increasing _ j hn)
  positivity

/-- The sharp uniform NNI cutoff for every k>=2. -/
theorem nni_positive (a b c d : BTree) (k : ℕ) (hk : 2 ≤ k)
    (hn : 3 * k + 3 ≤ a.leaves + b.leaves + c.leaves + d.leaves) :
    0 < (nniGap a b c d).coeff k := by
  have hb := path_size_bound a b c d
  have hk' : k = (k - 2) + 2 := by omega
  rw [hk']
  exact nni_positive_of_core_size a b c d (k - 2) (by omega)

/-- Edges incident to singleton branches have an improved local guarantee. -/
theorem nni_positive_with_singletons (a b c d : BTree) (k : ℕ) (hk : 2 ≤ k)
    (hn : 3 * k + 3 ≤ a.leaves + b.leaves + c.leaves + d.leaves +
      singletonBranches a b c d) :
    0 < (nniGap a b c d).coeff k := by
  have hb := path_size_exact a b c d
  have hk' : k = (k - 2) + 2 := by omega
  rw [hk']
  exact nni_positive_of_core_size a b c d (k - 2) (by omega)

theorem caterpillar_leaves (n : ℕ) : (caterpillar n).leaves = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [caterpillar, BTree.leaves, ih]; omega

theorem sharp_family_size (j : ℕ) :
    cherry.leaves + cherry.leaves + cherry.leaves + (caterpillar (3 * j + 1)).leaves =
      3 * (j + 2) + 2 := by
  simp [cherry, BTree.leaves, caterpillar_leaves]
  omega

/-- At one fewer leaf the old tree has a strictly better NNI neighbour. -/
theorem sharp_family_negative (j : ℕ) :
    (nniGap cherry cherry cherry (caterpillar (3 * j + 1))).coeff (j + 2) < 0 := by
  rw [nni_gap_coefficient]
  have h : forestPoly (pathSizes cherry cherry cherry (caterpillar (3 * j + 1))) =
      pathPoly (3 * j) := by
    simp [pathSizes, cherry, BTree.leaves, caterpillar_leaves, forestPoly, pathPoly]
  rw [h]
  have hn : coeffGap (pathPoly (3 * j)) j < 0 :=
    sub_neg.mpr (path_coeff_boundary_decreasing j)
  omega

theorem nni_up_to_positive (a b c d : BTree) (k : ℕ) (hk : 1 ≤ k)
    (hn : 3 * k + 3 ≤ a.leaves + b.leaves + c.leaves + d.leaves) :
    0 < ∑ j ∈ Finset.range (k + 1), (nniGap a b c d).coeff j := by
  apply Finset.sum_pos'
  · intro j hj
    have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    by_cases hj0 : j = 0
    · subst j; simp [nni_gap_zero]
    by_cases hj1 : j = 1
    · subst j; rw [nni_gap_one]; norm_num
    · exact le_of_lt (nni_positive a b c d j (by omega) (by omega))
  · exact ⟨1, Finset.mem_range.mpr (by omega), by rw [nni_gap_one]; norm_num⟩

end NNIParsimony
