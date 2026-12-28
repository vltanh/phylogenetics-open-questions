module

public import StarVariance.Moments

@[expose] public section
namespace StarVariance

set_option maxHeartbeats 0
set_option maxRecDepth 1000000


private def excluded (x : Option ℕ) (i : ℕ) : Bool :=
  match x with
  | none => false
  | some a => decide (a ≠ i)

private theorem keep_excluded (q : List ℕ) (x : Option ℕ) (i a b : ℕ)
    (hx : excluded x i = true) : excluded (keepOrResolve q x a b) i = true := by
  cases x <;> simp_all [excluded, keepOrResolve]

private theorem count_excluded (q r : List ℕ) (i j k : ℕ) (xs : List ℕ)
    (x y : Option ℕ) (h : excluded x i = true ∨ excluded y j = true) :
    count k q r xs x y i j = 0 := by
  have hn (a b : Option ℕ) (ha : excluded a i = true ∨ excluded b j = true) :
      ¬ (a = some i ∧ b = some j) := by
    rintro ⟨rfl,rfl⟩
    simp [excluded] at ha
  induction k generalizing xs x y with
  | zero => simp [count, resolvedCount, hn x y h]
  | succ k ih =>
    rw [count]
    split
    · simp [resolvedCount, hn x y h]
    · have hz (p : ℕ × ℕ × List ℕ) : count k q r p.2.2
          (keepOrResolve q x p.1 p.2.1) (keepOrResolve r y p.1 p.2.1) i j = 0 := by
        have h' := h.imp (keep_excluded q x i p.1 p.2.1) (keep_excluded r y j p.1 p.2.1)
        exact ih _ _ _ h'
      simp [hz]

private def cellCount : ℕ → List ℕ → List ℕ → List ℕ → Option ℕ → Option ℕ → ℕ → ℕ → ℕ
  | 0, _, _, xs, x, y, i, j => resolvedCount xs x y i j
  | k + 1, q, r, xs, x, y, i, j =>
      if excluded x i || excluded y j then 0 else
      if x.isSome && y.isSome then resolvedCount xs x y i j else
      ((mergers xs).map (fun p =>
        cellCount k q r p.2.2 (keepOrResolve q x p.1 p.2.1)
          (keepOrResolve r y p.1 p.2.1) i j)).sum

private theorem count_eq_cellCount (k : ℕ) (q r xs : List ℕ)
    (x y : Option ℕ) (i j : ℕ) :
    count k q r xs x y i j = cellCount k q r xs x y i j := by
  induction k generalizing xs x y with
  | zero => rfl
  | succ k ih =>
    rw [cellCount]
    split
    · rename_i h
      exact count_excluded q r i j (k+1) xs x y (Bool.or_eq_true_iff.mp h)
    · rw [count]
      simp only [ih]

private theorem disjoint_cell_0_0 :
    count 7 q0 r0 (initial 8) none none 0 0 = 176400 := by
  rw [count_eq_cellCount]
  decide +kernel

private theorem disjoint_cell_0_1 :
    count 7 q0 r0 (initial 8) none none 0 1 = 176400 := by
  rw [count_eq_cellCount]
  decide +kernel

private theorem disjoint_cell_0_2 :
    count 7 q0 r0 (initial 8) none none 0 2 = 176400 := by
  rw [count_eq_cellCount]
  decide +kernel

private theorem disjoint_cell_1_0 :
    count 7 q0 r0 (initial 8) none none 1 0 = 176400 := by
  rw [count_eq_cellCount]
  decide +kernel

private theorem disjoint_cell_1_1 :
    count 7 q0 r0 (initial 8) none none 1 1 = 176400 := by
  rw [count_eq_cellCount]
  decide +kernel

private theorem disjoint_cell_1_2 :
    count 7 q0 r0 (initial 8) none none 1 2 = 176400 := by
  rw [count_eq_cellCount]
  decide +kernel

private theorem disjoint_cell_2_0 :
    count 7 q0 r0 (initial 8) none none 2 0 = 176400 := by
  rw [count_eq_cellCount]
  decide +kernel

private theorem disjoint_cell_2_1 :
    count 7 q0 r0 (initial 8) none none 2 1 = 176400 := by
  rw [count_eq_cellCount]
  decide +kernel

private theorem disjoint_cell_2_2 :
    count 7 q0 r0 (initial 8) none none 2 2 = 176400 := by
  rw [count_eq_cellCount]
  decide +kernel

/-- Uniform-pair history counts for disjoint quartets. -/
theorem overlap0_counts : countTable 8 r0 =
    [176400,176400,176400,176400,176400,176400,176400,176400,176400] := by
  simp only [countTable, show List.range 3 = [0,1,2] by decide, List.flatMap_cons,
    List.map_cons, List.map_nil, List.flatMap_nil, List.cons_append, List.nil_append,
    Nat.reduceSub, disjoint_cell_0_0, disjoint_cell_0_1, disjoint_cell_0_2,
    disjoint_cell_1_0, disjoint_cell_1_1, disjoint_cell_1_2,
    disjoint_cell_2_0, disjoint_cell_2_1, disjoint_cell_2_2]

theorem overlap1_counts : countTable 7 r1 =
    [6300,6300,6300,6300,6300,6300,6300,6300,6300] := by
  simp only [countTable, count_eq_cellCount]
  decide +kernel

theorem overlap2_counts : countTable 6 r2 =
    [444,228,228,228,336,336,228,336,336] := by
  decide +kernel

theorem overlap3_counts : countTable 5 r3 =
    [36,12,12,12,36,12,12,12,36] := by
  decide +kernel

theorem history_totals :
    histories 5 = 180 ∧ histories 6 = 2700 ∧
    histories 7 = 56700 ∧ histories 8 = 1587600 := by decide +kernel

theorem overlap0_law : computedLaw 8 r0 = joint0 := by
  funext i j
  unfold computedLaw
  rw [overlap0_counts, history_totals.2.2.2]
  fin_cases i <;> fin_cases j <;> norm_num [joint0]

theorem overlap1_law : computedLaw 7 r1 = joint0 := by
  funext i j
  unfold computedLaw
  rw [overlap1_counts, history_totals.2.2.1]
  fin_cases i <;> fin_cases j <;> norm_num [joint0]

theorem overlap2_law : computedLaw 6 r2 = joint2 := by
  funext i j
  unfold computedLaw
  rw [overlap2_counts, history_totals.2.1]
  fin_cases i <;> fin_cases j <;> norm_num [joint2]

theorem overlap3_law : computedLaw 5 r3 = joint3 := by
  funext i j
  unfold computedLaw
  rw [overlap3_counts, history_totals.1]
  fin_cases i <;> fin_cases j <;> norm_num [joint3]

theorem source_overlap2_incorrect : joint2 ≠ sourceJoint2 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  norm_num [joint2, sourceJoint2] at h00

theorem source_overlap3_incorrect : joint3 ≠ sourceJoint3 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  norm_num [joint3, sourceJoint3] at h00

/- Theorem 2: complete contrast-space covariance algebra. -/
theorem joint2_rows (i : Fin 3) : (∑ j, joint2 i j) = 1/3 := by
  fin_cases i <;> norm_num [joint2, Fin.sum_univ_succ]

theorem joint3_rows (i : Fin 3) : (∑ j, joint3 i j) = 1/3 := by
  fin_cases i <;> norm_num [joint3, Fin.sum_univ_succ]

theorem joint2_nonneg (i j : Fin 3) : 0 ≤ joint2 i j := by
  fin_cases i <;> fin_cases j <;> norm_num [joint2]

theorem joint3_nonneg (i j : Fin 3) : 0 ≤ joint3 i j := by
  fin_cases i <;> fin_cases j <;> norm_num [joint3]

theorem marginal_eigenvectors :
    applyTable multinomialCov contrast1 = (fun i => (1/3)*contrast1 i) ∧
    applyTable multinomialCov contrast2 = (fun i => (1/3)*contrast2 i) := by
  constructor <;> funext i <;> fin_cases i <;>
    norm_num [applyTable, multinomialCov, contrast1, contrast2, Fin.sum_univ_succ]

theorem overlap2_eigenvectors :
    applyTable (crossCov joint2) contrast1 = (fun i => (2/25)*contrast1 i) ∧
    applyTable (crossCov joint2) contrast2 = (fun _ => 0) := by
  constructor <;> funext i <;> fin_cases i <;>
    norm_num [applyTable, crossCov, joint2, contrast1, contrast2, Fin.sum_univ_succ]

theorem overlap3_eigenvectors :
    applyTable (crossCov joint3) contrast1 = (fun i => (2/15)*contrast1 i) ∧
    applyTable (crossCov joint3) contrast2 = (fun i => (2/15)*contrast2 i) := by
  constructor <;> funext i <;> fin_cases i <;>
    norm_num [applyTable, crossCov, joint3, contrast1, contrast2, Fin.sum_univ_succ]

theorem contrast_geometry :
    (∑ i, contrast1 i * contrast2 i) = 0 ∧
    (∑ i, (contrast1 i)^2) = 6 ∧ (∑ i, (contrast2 i)^2) = 2 := by
  norm_num [contrast1, contrast2, Fin.sum_univ_succ]

theorem canonical_correlations :
    (2/25 : ℚ)/(1/3) = 6/25 ∧ (2/15 : ℚ)/(1/3) = 2/5 := by norm_num

theorem overlap2_flag_factorization (i j : Fin 3) :
    joint2 i j = flagJoint (flag i) (flag j) * withinFlag i * withinFlag j := by
  fin_cases i <;> fin_cases j <;> norm_num [joint2, flagJoint, flag, withinFlag]

theorem overlap3_refresh_factorization (i j : Fin 3) :
    joint3 i j = (if i = j then 2/15 else 0) + 1/15 := by
  fin_cases i <;> fin_cases j <;> norm_num [joint3]

/- Theorem 3: exact finite-locus count experiment, for every number of loci. -/
theorem singleWalk_const (m : ℕ) (p : Fin 3 → ℚ)
    (hp : (∑ i, p i) = 1) (a : Counts) (c : ℚ) :
    singleWalk p (fun _ => c) m a = c := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih =>
      simp only [singleWalk]
      simp_rw [ih]
      rw [← Finset.sum_mul, hp, one_mul]

theorem pairWalk_const (m : ℕ) (j : Table)
    (hj : (∑ i, ∑ k, j i k) = 1) (a b : Counts) (c : ℚ) :
    pairWalk j (fun _ _ => c) m a b = c := by
  induction m generalizing a b with
  | zero => rfl
  | succ m ih =>
      simp only [pairWalk]
      simp_rw [ih, ← Finset.sum_mul]
      rw [hj, one_mul]

theorem pairWalk_add (m : ℕ) (j : Table)
    (f g : Counts → Counts → ℚ) (a b : Counts) :
    pairWalk j (fun x y => f x y + g x y) m a b =
      pairWalk j f m a b + pairWalk j g m a b := by
  induction m generalizing a b with
  | zero => rfl
  | succ m ih =>
      simp only [pairWalk]
      simp_rw [ih, mul_add, Finset.sum_add_distrib]

theorem pairWalk_nonneg (m : ℕ) (j : Table)
    (hj : ∀ i k, 0 ≤ j i k) (f : Counts → Counts → ℚ)
    (hf : ∀ x y, 0 ≤ f x y) (a b : Counts) : 0 ≤ pairWalk j f m a b := by
  induction m generalizing a b with
  | zero => exact hf a b
  | succ m ih =>
      simp only [pairWalk]
      apply Finset.sum_nonneg
      intro i _
      apply Finset.sum_nonneg
      intro k _
      exact mul_nonneg (hj i k) (ih (inc a i) (inc b k))

theorem pairWalk_marginal (m : ℕ) (j : Table) (p : Fin 3 → ℚ)
    (hj : ∀ i, (∑ k, j i k) = p i) (f : Counts → ℚ) (a b : Counts) :
    pairWalk j (fun x _ => f x) m a b = singleWalk p f m a := by
  induction m generalizing a b with
  | zero => rfl
  | succ m ih =>
      simp only [pairWalk, singleWalk]
      simp_rw [ih, ← Finset.sum_mul, hj]

theorem pairWalk_product (m : ℕ) (p q : Fin 3 → ℚ)
    (f g : Counts → ℚ) (a b : Counts) :
    pairWalk (fun i k => p i*q k) (fun x y => f x*g y) m a b =
      singleWalk p f m a * singleWalk q g m b := by
  induction m generalizing a b with
  | zero => rfl
  | succ m ih =>
      simp only [pairWalk, singleWalk]
      simp_rw [ih]
      simp only [Fin.sum_univ_succ]
      ring

theorem independent_outliers (m : ℕ) (rule : Counts → Bool) :
    outlierJoint m joint0 rule = (outlierMean m rule)^2 := by
  have h : joint0 = (fun i k => uniform i * uniform k) := by
    funext i k
    norm_num [joint0, uniform]
  unfold outlierJoint outlierMean
  rw [h, pairWalk_product, pow_two]

theorem overlap2_marginal (m : ℕ) (rule : Counts → Bool) :
    pairWalk joint2 (fun a _ => indicator rule a) m zeroCounts zeroCounts =
      outlierMean m rule := by
  exact pairWalk_marginal m joint2 uniform (fun i => joint2_rows i)
    (indicator rule) zeroCounts zeroCounts

theorem overlap3_marginal (m : ℕ) (rule : Counts → Bool) :
    pairWalk joint3 (fun a _ => indicator rule a) m zeroCounts zeroCounts =
      outlierMean m rule := by
  exact pairWalk_marginal m joint3 uniform (fun i => joint3_rows i)
    (indicator rule) zeroCounts zeroCounts

theorem overlap3_refresh_step (m : ℕ) (f : Counts → Counts → ℚ) (a b : Counts) :
    pairWalk joint3 f (m+1) a b =
      (2/15)*(∑ i, pairWalk joint3 f m (inc a i) (inc b i)) +
      (1/15)*(∑ i, ∑ k, pairWalk joint3 f m (inc a i) (inc b k)) := by
  simp only [pairWalk, Fin.sum_univ_succ]
  norm_num [joint3]
  ring

theorem pearson_symmetric (m : ℕ) (t : ℚ) : SymmetricRule (pearsonRule m t) := by
  intro e a
  have h : (∑ i, ((a ∘ e) i : ℚ)^2) = ∑ i, (a i : ℚ)^2 := by
    simpa only [Function.comp_apply] using Equiv.sum_comp e (fun i => (a i : ℚ)^2)
  unfold pearsonRule
  rw [h]

theorem g_symmetric (m : ℕ) (α : ℚ) : SymmetricRule (gRule m α) := by
  intro e a
  have h : (∏ i, ((a ∘ e) i : ℚ)^((a ∘ e) i)) = ∏ i, (a i : ℚ)^(a i) := by
    simpa only [Function.comp_apply] using Equiv.prod_comp e (fun i => (a i : ℚ)^(a i))
  unfold gRule
  rw [h]

theorem three_locus_g_rule (a b c : ℕ) (h : a+b+c=3) :
    gRule 3 (1/20) ![a,b,c] = constantRule3 ![a,b,c] := by
  have ha : a ≤ 3 := by omega
  have hb : b ≤ 3 := by omega
  have hc : c ≤ 3 := by omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;>
    norm_num [gRule, constantRule3, Fin.prod_univ_succ] at *

theorem three_locus_pearson_iff (a b c : ℕ) (h : a+b+c=3)
    (t : ℚ) (ht : 2 ≤ t) (ht6 : t < 6) :
    3*((a:ℚ)^2+(b:ℚ)^2+(c:ℚ)^2)-9 > 3*t ↔ a=3 ∨ b=3 ∨ c=3 := by
  have ha : a ≤ 3 := by omega
  have hb : b ≤ 3 := by omega
  have hc : c ≤ 3 := by omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;> norm_num at *
  all_goals linarith

theorem published_g_three_locus_mean : outlierMean 3 (gRule 3 (1/20)) = 1/9 := by decide +kernel

theorem published_g_three_locus_joint (j : Table) :
    outlierJoint 3 j (gRule 3 (1/20)) = outlierJoint 3 j constantRule3 := by
  norm_num [outlierJoint, pairWalk, indicator, gRule, constantRule3,
    zeroCounts, inc, Fin.sum_univ_succ, Fin.prod_univ_succ]

theorem three_locus_mean : outlierMean 3 constantRule3 = 1/9 := by decide +kernel

theorem three_locus_pair2 : outlierJoint 3 joint2 constantRule3 = 18433/1265625 := by decide +kernel

theorem three_locus_pair3 : outlierJoint 3 joint3 constantRule3 = 29/1125 := by decide +kernel

/- Theorem 4: exact second moment and bias correction. Parameters are the actual
   one- and two-quartet event probabilities, with the indicated overlap counts. -/
theorem second_moment_decomposition (N c2 c3 α p b2 b3 : ℚ) :
    secondNumerator N c2 c3 α p b2 b3 =
      varianceNumerator c2 c3 p b2 b3 + N*(p-α)^2 := by
  unfold secondNumerator varianceNumerator
  ring

theorem normalized_second_moment (N c2 c3 α p b2 b3 : ℚ) :
    secondNumerator N c2 c3 α p b2 b3 / (α*(1-α)) =
      varianceNumerator c2 c3 p b2 b3 / (α*(1-α)) +
        N*(p-α)^2 / (α*(1-α)) := by
  rw [second_moment_decomposition, add_div]

theorem calibrated_variance (n : ℕ) (α v2 v3 : ℚ) (hα : α ≠ 0) (hα1 : α ≠ 1) :
    starVariance n α α (α^2+v2) (α^2+v3) =
      1 + (3*((n:ℚ)-4)*((n:ℚ)-5)*v2 + 4*((n:ℚ)-4)*v3)/(α*(1-α)) := by
  have h : α*(1-α) ≠ 0 := mul_ne_zero hα (sub_ne_zero.mpr (Ne.symm hα1))
  unfold starVariance varianceNumerator
  field_simp [h]
  ring

theorem first_series_coefficient_gaps :
    (1/2 : ℚ)*((6/25)^2-(2/11)^2) = 928/75625 ∧
    (2/5 : ℚ)^2-(11/35)^2 = 3/49 := by norm_num

end StarVariance
