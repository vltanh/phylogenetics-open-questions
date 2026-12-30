import NNIParsimony.Global

set_option autoImplicit false

namespace NNIParsimony
open Polynomial

/-! A concrete path with two distinguished leaf endpoints. Each member of `bs`
is an actual rooted binary subtree hanging off that path. The endpoint states
are fixed while all other leaf states are enumerated by `outcomes`. -/

theorem fib_next (n : ℕ) (hn : 0 < n) :
    fibPoly n + 2 * X * fibPoly (n - 1) = fibPoly (n + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel] using (fib_recur m).symm

/-- The antisymmetric endpoint component is multiplied by one explicit
factor each time an actual rooted subtree is attached. -/
theorem spine_profile_difference (bs : List BTree) :
    (profile (spineOutcomes bs .zero)).zero -
        (profile (spineOutcomes bs .one)).zero = forestPoly (correlationSizes bs) ∧
    (profile (spineOutcomes bs .zero)).one -
        (profile (spineOutcomes bs .one)).one = -forestPoly (correlationSizes bs) ∧
    (profile (spineOutcomes bs .zero)).both -
        (profile (spineOutcomes bs .one)).both = 0 := by
  induction bs with
  | nil => simp [spineOutcomes, profile, plusProfile, atomProfile,
      emptyProfile, correlationSizes, forestPoly]
  | cons b bs ih =>
    rcases ih with ⟨hz, ho, hb⟩
    have hf := fib_next b.leaves (leaves_positive b)
    have hp : fibPoly (b.leaves + 1) = pathPoly (b.leaves - 1) := by
      rw [fib_as_path _ (by omega)]
      congr 1
    rw [hp] at hf
    simp only [spineOutcomes, profile_product, tree_profile,
      show correlationSizes (b :: bs) = (b.leaves - 1) :: correlationSizes bs from rfl,
      forestPoly, mixProfile]
    constructor
    · linear_combination
        (fibPoly b.leaves + 2 * X * fibPoly (b.leaves - 1)) * hz +
        fibPoly b.leaves * hb + forestPoly (correlationSizes bs) * hf
    constructor
    · linear_combination
        (fibPoly b.leaves + 2 * X * fibPoly (b.leaves - 1)) * ho +
        fibPoly b.leaves * hb - forestPoly (correlationSizes bs) * hf
    · linear_combination
        X * fibPoly b.leaves * hz + X * fibPoly b.leaves * ho +
        (2 * X * fibPoly (b.leaves - 1)) * hb

theorem endpoint_zero (bs : List BTree) (t : Shade) :
    endpointGenerating bs .zero t =
      (profile (spineOutcomes bs t)).zero +
      X * (profile (spineOutcomes bs t)).one +
      (profile (spineOutcomes bs t)).both := by
  have h := profile_total ((spineOutcomes bs t).map (joinOutcome ⟨.zero, 0⟩))
  rw [profile_map_join] at h
  simpa [endpointGenerating, List.map_map, Function.comp_def, atomProfile, mixProfile,
    add_comm, add_left_comm, add_assoc] using h

theorem endpoint_one (bs : List BTree) (t : Shade) :
    endpointGenerating bs .one t =
      X * (profile (spineOutcomes bs t)).zero +
      (profile (spineOutcomes bs t)).one +
      (profile (spineOutcomes bs t)).both := by
  have h := profile_total ((spineOutcomes bs t).map (joinOutcome ⟨.one, 0⟩))
  rw [profile_map_join] at h
  simpa [endpointGenerating, List.map_map, Function.comp_def, atomProfile, mixProfile,
    add_comm, add_left_comm, add_assoc] using h

/-- The exact signed generating function is derived from the complete
literal Fitch enumeration, with no score-distribution assumption. -/
theorem endpoint_correlation_formula (bs : List BTree) :
    endpointCorrelation bs = 2 * (1 - X) * forestPoly (correlationSizes bs) := by
  rcases spine_profile_difference bs with ⟨hz, ho, hb⟩
  unfold endpointCorrelation
  rw [endpoint_zero, endpoint_one, endpoint_zero, endpoint_one]
  linear_combination (1 - X) * hz - (1 - X) * ho

theorem one_sub_X_cumulative (p : Poly) (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), (2 * (1 - X) * p).coeff j) = 2 * p.coeff k := by
  induction k with
  | zero => simp [mul_sub, sub_mul]
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have hc : (2 * (1 - X) * p).coeff (k + 1) =
          2 * p.coeff (k + 1) - 2 * p.coeff k := by
        have hp : 2 * (1 - X) * p = 2 * p - 2 * (X * p) := by ring
        rw [hp]
        simp [coeff_X_mul]
      rw [hc]
      ring

/-- This is the signed two-leaf statistic in the complete cumulative alignment. -/
theorem endpoint_cumulative_formula (bs : List BTree) (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), (endpointCorrelation bs).coeff j) =
      2 * (forestPoly (correlationSizes bs)).coeff k := by
  rw [endpoint_correlation_formula, one_sub_X_cumulative]

/-- One extra separator vertex joins two paths. The correction counts exactly
the independent sets containing that vertex, including empty end paths. -/
theorem path_separator (a b : ℕ) :
    pathPoly (a + b + 1) = pathPoly a * pathPoly b +
      2 * X * (pathPoly (a - 1) * pathPoly (b - 1)) := by
  have h := fib_add (a + 1) (b + 1)
  rw [show a + 1 + (b + 1) + 1 = (a + b + 1) + 2 by omega,
    fib_path, fib_path, fib_path,
    fib_as_path (a + 1) (by omega), fib_as_path (b + 1) (by omega)] at h
  simpa [show a + 1 - 2 = a - 1 by omega,
    show b + 1 - 2 = b - 1 by omega, mul_assoc] using h

theorem separatedSpan_cons (a : ℕ) (ns : List ℕ) (hns : ns ≠ []) :
    separatedSpan (a :: ns) = a + separatedSpan ns + 1 := by
  cases ns with
  | nil => contradiction
  | cons b bs => simp [separatedSpan]; omega

/-- Adding separator vertices coefficientwise dominates the disconnected paths. -/
theorem forest_separated_upper (ns : List ℕ) (k : ℕ) :
    (forestPoly ns).coeff k ≤ (pathPoly (separatedSpan ns)).coeff k := by
  induction ns generalizing k with
  | nil => simp [forestPoly, separatedSpan, pathPoly]
  | cons a ns ih =>
    cases ns with
    | nil => simp [forestPoly, separatedSpan]
    | cons b bs =>
      have htail : b :: bs ≠ [] := by simp
      rw [separatedSpan_cons a _ htail, path_separator, coeff_add]
      have hm : (forestPoly (a :: b :: bs)).coeff k ≤
          (pathPoly a * pathPoly (separatedSpan (b :: bs))).coeff k := by
        change (pathPoly a * forestPoly (b :: bs)).coeff k ≤ _
        rw [coeff_mul, coeff_mul]
        apply Finset.sum_le_sum
        intro uv huv
        apply mul_le_mul_of_nonneg_left (ih uv.2)
        exact path_coeff_nonnegative a uv.1
      have hc : 0 ≤ (2 * X * (pathPoly (a - 1) *
          pathPoly (separatedSpan (b :: bs) - 1))).coeff k := by
        cases k with
        | zero => simp
        | succ k =>
          have he : 2 * X * (pathPoly (a - 1) *
              pathPoly (separatedSpan (b :: bs) - 1)) =
              2 * (X * forestPoly [a - 1, separatedSpan (b :: bs) - 1]) := by
            simp [forestPoly]; ring
          rw [he]
          simp only [coeff_ofNat_mul, coeff_X_mul]
          exact mul_nonneg (by norm_num) (forest_coeff_nonnegative _ _)
      exact le_trans hm (le_add_of_nonneg_right hc)

/-- At every nonconstant cutoff with `2*k ≤ span`, a path with a separator
has strictly more k-sets than the corresponding disconnected path forest. -/
theorem forest_separated_strict (a b : ℕ) (ns : List ℕ) (k : ℕ)
    (hk : 1 ≤ k) (hn : 2 * k ≤ separatedSpan (a :: b :: ns)) :
    (forestPoly (a :: b :: ns)).coeff k <
      (pathPoly (separatedSpan (a :: b :: ns))).coeff k := by
  have htail : b :: ns ≠ [] := by simp
  have hspan := separatedSpan_cons a (b :: ns) htail
  have hdegree : k - 1 ≤
      ((a - 1 + 1) / 2) + ((separatedSpan (b :: ns) - 1 + 1) / 2) := by
    omega
  have hc : 0 < (2 * X * (pathPoly (a - 1) *
      pathPoly (separatedSpan (b :: ns) - 1))).coeff k := by
    have he : 2 * X * (pathPoly (a - 1) *
        pathPoly (separatedSpan (b :: ns) - 1)) =
        2 * (X * forestPoly [a - 1, separatedSpan (b :: ns) - 1]) := by
      simp [forestPoly]; ring
    rw [he, show k = (k - 1) + 1 by omega]
    simp only [coeff_ofNat_mul, coeff_X_mul]
    have hp := (forest_support [a - 1, separatedSpan (b :: ns) - 1] (k - 1)).mpr
      (by simpa using hdegree)
    exact mul_pos (by norm_num) hp
  have hm : (forestPoly (a :: b :: ns)).coeff k ≤
      (pathPoly a * pathPoly (separatedSpan (b :: ns))).coeff k := by
    change (pathPoly a * forestPoly (b :: ns)).coeff k ≤ _
    rw [coeff_mul, coeff_mul]
    apply Finset.sum_le_sum
    intro uv huv
    exact mul_le_mul_of_nonneg_left (forest_separated_upper (b :: ns) uv.2)
      (path_coeff_nonnegative a uv.1)
  rw [hspan, path_separator, coeff_add]
  exact lt_of_le_of_lt hm (lt_add_of_pos_right _ hc)

/-- In this concrete two-endpoint representation, one off-path branch is
exactly a cherry. The statistic recognizes that case at the uniform cutoff. -/
theorem endpoint_cumulative_cherry_iff (bs : List BTree) (hbs : bs ≠ [])
    (k : ℕ) (hk : 1 ≤ k) (hn : 2 * k ≤ separatedSpan (correlationSizes bs)) :
    (∑ j ∈ Finset.range (k + 1), (endpointCorrelation bs).coeff j) =
        2 * (pathPoly (separatedSpan (correlationSizes bs))).coeff k ↔
      bs.length = 1 := by
  rw [endpoint_cumulative_formula]
  cases bs with
  | nil => contradiction
  | cons a bs =>
    cases bs with
    | nil => simp [correlationSizes, forestPoly, separatedSpan]
    | cons b bs =>
      have hs := forest_separated_strict (a.leaves - 1) (b.leaves - 1)
        (correlationSizes bs) k hk hn
      have hne : 2 * (forestPoly (correlationSizes (a :: b :: bs))).coeff k ≠
          2 * (pathPoly (separatedSpan (correlationSizes (a :: b :: bs)))).coeff k := by
        change 2 * (forestPoly ((a.leaves - 1) :: (b.leaves - 1) ::
          correlationSizes bs)).coeff k ≠
            2 * (pathPoly (separatedSpan ((a.leaves - 1) :: (b.leaves - 1) ::
              correlationSizes bs))).coeff k
        omega
      simp [hne]

theorem endpoint_cumulative_upper (bs : List BTree) (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), (endpointCorrelation bs).coeff j) ≤
      2 * (pathPoly (separatedSpan (correlationSizes bs))).coeff k := by
  rw [endpoint_cumulative_formula]
  exact mul_le_mul_of_nonneg_left (forest_separated_upper (correlationSizes bs) k)
    (by norm_num)

theorem correlation_leaf_sum (bs : List BTree) :
    (bs.map BTree.leaves).sum = (correlationSizes bs).sum + bs.length := by
  induction bs with
  | nil => simp [correlationSizes]
  | cons b bs ih =>
      have hb := leaves_positive b
      simp only [List.map_cons, List.sum_cons, List.length_cons,
        correlationSizes] at ih ⊢
      omega

theorem correlation_span_leaves (bs : List BTree) (hbs : bs ≠ []) :
    separatedSpan (correlationSizes bs) + 3 = 2 + (bs.map BTree.leaves).sum := by
  have hs := correlation_leaf_sum bs
  have hl : 0 < bs.length := List.length_pos_iff.mpr hbs
  simp only [separatedSpan, correlationSizes, List.length_map] at hs ⊢
  omega

/-- Leaf-count form: the total tree has the two endpoints plus the leaves of
all hanging subtrees. All and only cherries attain the displayed maximum. -/
theorem endpoint_cherry_leaf_threshold (bs : List BTree) (hbs : bs ≠ [])
    (k : ℕ) (hk : 1 ≤ k) (hn : 2 * k + 3 ≤ 2 + (bs.map BTree.leaves).sum) :
    (∑ j ∈ Finset.range (k + 1), (endpointCorrelation bs).coeff j) =
        2 * (pathPoly ((bs.map BTree.leaves).sum - 1)).coeff k ↔
      bs.length = 1 := by
  have hs := correlation_span_leaves bs hbs
  have hspan : separatedSpan (correlationSizes bs) =
      (bs.map BTree.leaves).sum - 1 := by omega
  rw [← hspan]
  exact endpoint_cumulative_cherry_iff bs hbs k hk (by omega)

/-- The cutoff is sharp for this statistic: two nonempty hanging branches
can attain the cherry value when n=2k+2, for every k≥2. -/
theorem correlation_boundary_tie (j : ℕ) :
    (forestPoly [1, 2 * j + 1]).coeff (j + 2) =
      (pathPoly (2 * j + 3)).coeff (j + 2) := by
  have h := path_separator 1 (2 * j + 1)
  have he : 2 * X * (pathPoly (1 - 1) * pathPoly (2 * j + 1 - 1)) =
      2 * (X * pathPoly (2 * j)) := by
    simp [pathPoly]
    ring
  rw [show 1 + (2 * j + 1) + 1 = 2 * j + 3 by omega, he] at h
  have hz : (pathPoly (2 * j)).coeff (j + 1) = 0 := by
    have hn := path_coeff_nonnegative (2 * j) (j + 1)
    have hs := path_support (2 * j) (j + 1)
    omega
  have hc := congrArg (fun p : Poly => p.coeff (j + 2)) h
  simp only [coeff_add, coeff_ofNat_mul,
    show j + 2 = (j + 1) + 1 by omega, coeff_X_mul, hz, mul_zero, add_zero] at hc
  simpa [forestPoly] using hc.symm

theorem endpoint_sharp_family_size (j : ℕ) :
    2 + ([cherry, caterpillar (2 * j + 1)].map BTree.leaves).sum =
      2 * (j + 2) + 2 := by
  simp [cherry, BTree.leaves, caterpillar_leaves]
  omega

theorem endpoint_sharp_family_tie (j : ℕ) :
    (∑ k ∈ Finset.range (j + 3),
      (endpointCorrelation [cherry, caterpillar (2 * j + 1)]).coeff k) =
      2 * (pathPoly (2 * j + 3)).coeff (j + 2) := by
  rw [show j + 3 = (j + 2) + 1 by omega, endpoint_cumulative_formula]
  have hs : correlationSizes [cherry, caterpillar (2 * j + 1)] =
      [1, 2 * j + 1] := by
    simp [correlationSizes, cherry, BTree.leaves, caterpillar_leaves]
  rw [hs, correlation_boundary_tie]

end NNIParsimony
