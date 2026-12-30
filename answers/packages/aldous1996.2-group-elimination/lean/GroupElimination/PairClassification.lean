module
public import GroupElimination.PairFinite
public import GroupElimination.Main
public import GroupElimination.Threshold
import all GroupElimination.Rigidity
import Mathlib.Tactic

public section
namespace GroupElimination

private theorem pair_example_contrast {W : Weights} (h : Elimination W) {i j : ℕ}
    (hi : 0 < i) (hj : 0 < j) : PairContrast W i j :=
  pair_contrast_of_patterns W (n := i+j) (fun t _ => h 2 (by decide) t) hi hj le_rfl

private theorem pair_candidate (W : Weights) (h₆ : PairContrast W 2 2)
    (h₇ : PairContrast W 2 3) (h₈ : PairContrast W 2 4) (g₈ : PairContrast W 3 3) :
    ∃ V : Weights, Elimination V ∧ (V.q = combTable ∨ V.q = pdaTable ∨ V.q = yuleTable) ∧
      W.q 1 1 = V.q 1 1 := by
  rcases pair_contrast_trichotomy W h₆ h₇ h₈ g₈ with hc | hy | hp
  · exact ⟨comb, comb_elimination, Or.inl comb_table, hc.trans example_moments.1.symm⟩
  · exact ⟨yule, yule_elimination, Or.inr (Or.inr rfl), hy.trans example_moments.2.2.symm⟩
  · exact ⟨pda, pda_elimination, Or.inr (Or.inl rfl), hp.trans example_moments.2.1.symm⟩

private theorem pair_prefix_law {W V : Weights} {n : ℕ}
    (same : ∀ i j, i+j ≤ n → W.q i j = V.q i j)
    (hv : Elimination V) (c : ℕ) (t : Pattern) (hc : 0 < c) (bound : c+leaves t ≤ n+2) :
    joint W c t = clade W c (leaves t) * mass W t := by
  have agree (i j : ℕ) (lt : i+j < n+1) := same i j (by omega)
  have masses (u : Pattern) (b : leaves u ≤ n+1) : mass W u = mass V u := by
    induction u with
    | block _ => rfl
    | fork l r il ir =>
      simp only [leaves] at b
      simp only [mass, split_agree agree (leaves_pos l) (leaves_pos r) (by omega),
        il (by omega), ir (by omega)]
  have joints : joint W c t = joint V c t := by
    induction t with
    | block a =>
      simp only [leaves] at bound
      exact clade_agree agree hc _ (by omega)
    | fork l r il ir =>
      have lp := leaves_pos l
      have rp := leaves_pos r
      simp only [joint, split_agree agree (a := c) (b := leaves l + leaves r)
        hc (by omega) (by simp only [leaves] at bound; omega),
        masses (.fork l r) (by omega)]
      simp only [leaves] at bound
      rw [split_agree agree (a := c + leaves l) (by omega) rp (by omega),
        split_agree agree (b := c + leaves r) lp (by omega) (by omega),
        il (by omega), ir (by omega), masses l (by omega), masses r (by omega)]
  rw [joints, masses _ (by omega), clade_agree agree hc _ (by omega), hv c hc]

/-- For `n ≥ 6`, pair elimination on up to `n` survivors determines every split on
up to `n+2` leaves. The choice of model is shared by all these splits. -/
theorem pair_prefix_classification (W : Weights) (n : ℕ) (hn : 6 ≤ n) :
    (∀ t, leaves t ≤ n → joint W 2 t = clade W 2 (leaves t) * mass W t) ↔
      (∀ i j, i+j ≤ n → W.q i j = combTable i j) ∨
      (∀ i j, i+j ≤ n → W.q i j = pdaTable i j) ∨
      (∀ i j, i+j ≤ n → W.q i j = yuleTable i j) := by
  constructor
  · intro h
    have test {i j : ℕ} := @pair_contrast_of_patterns W n i j h
    obtain ⟨V,hv,model,quartet⟩ := pair_candidate W
      (test (by decide) (by decide) (by omega)) (test (by decide) (by decide) (by omega))
      (test (by decide) (by decide) (by omega)) (test (by decide) (by decide) (by omega))
    have same := pair_rigid_prefix W V n quartet
      (fun _ _ _ => test (by decide) (by omega) (by omega))
      (fun _ _ _ => pair_example_contrast hv (by decide) (by omega))
    rcases model with g | g | g
    · exact Or.inl (g ▸ same)
    · exact Or.inr (Or.inl (g ▸ same))
    · exact Or.inr (Or.inr (g ▸ same))
  · rintro (hc | hp | hy) t ht
    · rw [← comb_table] at hc
      exact pair_prefix_law hc comb_elimination 2 t (by decide) (by omega)
    · exact pair_prefix_law (V := pda) hp pda_elimination 2 t (by decide) (by omega)
    · exact pair_prefix_law (V := yule) hy yule_elimination 2 t (by decide) (by omega)

/-- From eight leaves onward, pair tests imply all group tests through the same size. -/
theorem pair_prefix_elimination_iff (W : Weights) (n : ℕ) (hn : 6 ≤ n) :
    (∀ t, leaves t ≤ n → joint W 2 t = clade W 2 (leaves t) * mass W t) ↔
    (∀ c t, 0<c → c+leaves t ≤ n+2 → joint W c t = clade W c (leaves t) * mass W t) := by
  constructor
  · intro h
    rcases (pair_prefix_classification W n hn).mp h with h | h | h
    · rw [← comb_table] at h
      exact pair_prefix_law h comb_elimination
    · exact pair_prefix_law (V := pda) h pda_elimination
    · exact pair_prefix_law (V := yule) h yule_elimination
  · exact fun h t ht => h 2 t (by decide) (by omega)

private theorem pair_contrast_model (W : Weights)
    (h : ∀ k, k % 2 = 0 → PairContrast W 2 (k+2))
    (h₇ : PairContrast W 2 3) (g₈ : PairContrast W 3 3) :
    Elimination W ∧ (W.q = combTable ∨ W.q = pdaTable ∨ W.q = yuleTable) := by
  obtain ⟨V,hv,model,quartet⟩ := pair_candidate W (h 0 (by decide)) h₇ (h 2 (by decide)) g₈
  have eq : W = V := by
    apply eq_of_table
    funext i j
    exact pair_rigid_prefix W V (i+j) quartet (fun k _ => h k)
      (fun _ _ _ => pair_example_contrast hv (by decide) (by omega)) i j le_rfl
  exact eq ▸ And.intro hv model

/-- On each even size, compare survivor splits with smaller sides one and two.
The additional comparisons use the five-leaf survivor split 2+3 and the six-leaf
survivor split 3+3. -/
theorem pair_contrasts_iff (W : Weights) :
    ((∀ k, k % 2 = 0 → PairContrast W 2 (k+2)) ∧
      PairContrast W 2 3 ∧ PairContrast W 3 3) ↔ Elimination W := by
  constructor
  · rintro ⟨h,h₇,g₈⟩
    exact (pair_contrast_model W h h₇ g₈).1
  · intro h
    exact ⟨fun _ _ => pair_example_contrast h (by decide) (by omega),
      pair_example_contrast h (by decide) (by decide),
      pair_example_contrast h (by decide) (by decide)⟩

/-- Eliminating a prescribed pair characterizes full group elimination. -/
theorem pair_elimination_iff (W : Weights) :
    (∀ t, joint W 2 t = clade W 2 (leaves t) * mass W t) ↔ Elimination W := by
  refine ⟨fun h => (pair_contrasts_iff W).mp ?_, fun h => h 2 (by decide)⟩
  have test {i j : ℕ} := @pair_contrast_of_patterns W (i+j) i j (fun t _ => h t)
  exact ⟨fun _ _ => test (by decide) (by omega) le_rfl,
    test (by decide) (by decide) le_rfl, test (by decide) (by decide) le_rfl⟩

theorem pair_classification (W : Weights) :
    (∀ t, joint W 2 t = clade W 2 (leaves t) * mass W t) ↔
      W.q = combTable ∨ W.q = pdaTable ∨ W.q = yuleTable := by
  constructor
  · intro h
    have test {i j : ℕ} := @pair_contrast_of_patterns W (i+j) i j (fun t _ => h t)
    exact (pair_contrast_model W (fun _ _ => test (by decide) (by omega) le_rfl)
      (test (by decide) (by decide) le_rfl) (test (by decide) (by decide) le_rfl)).2
  · rintro (hc | hp | hy)
    · rw [eq_of_table (hc.trans comb_table.symm)]
      exact comb_elimination 2 (by decide)
    · rw [eq_of_table (V := pda) hp]
      exact pda_elimination 2 (by decide)
    · rw [eq_of_table (V := yule) hy]
      exact yule_elimination 2 (by decide)

/-- An infinite splitting rule passes all group tests through seven leaves and fails
a pair test on eight leaves, with a noncanonical quartet probability. -/
theorem pair_seven_leaf_obstruction : ∃ W : Weights,
    (∀ c t, 0<c → c+leaves t ≤ 7 → joint W c t = clade W c (leaves t) * mass W t) ∧
    (split W 2 2 ≠ 0 ∧ split W 2 2 ≠ 1/15 ∧ split W 2 2 ≠ 1/9) ∧
    ¬ (∀ t, leaves t ≤ 6 → joint W 2 t = clade W 2 (leaves t) * mass W t) := by
  obtain ⟨u,lo,hi,cubic⟩ := threshold_parameters
  obtain ⟨W,first,second⟩ := threshold_weights lo hi
  have data : ThresholdMoments W u := ⟨cubic,first,second⟩
  have h : split W 2 2 ≠ 0 ∧ split W 2 2 ≠ 1/15 ∧ split W 2 2 ≠ 1/9 := by
    rw [quartet_probability, first]
    have nz : 2-u ≠ 0 := by linarith
    refine ⟨?_,?_,?_⟩ <;> intro eq <;> field_simp [nz] at eq <;> linarith
  refine ⟨W,(bounded_elimination_iff W 7).mpr (fun _ _ _ => threshold_seven_tests data),
    h,fun eight => ?_⟩
  exact (pair_quartet W eight).elim h.1 (fun e => e.elim h.2.1 h.2.2)

end GroupElimination
