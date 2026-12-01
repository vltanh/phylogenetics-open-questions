import NNIParsimony.Cumulative

set_option autoImplicit false

namespace NNIParsimony
open Polynomial

theorem profile_total (os : List Outcome) :
    (os.map (fun o => (X : Poly) ^ o.score)).sum =
      (profile os).zero + (profile os).one + (profile os).both := by
  induction os with
  | nil => simp [profile, emptyProfile]
  | cons o os ih =>
    cases o with
    | mk shade score =>
      cases shade <;>
        simp [List.map_cons, List.sum_cons, ih, profile, plusProfile, atomProfile] <;>
        ring

/-- The complete actual score distribution is independent of the tree shape. -/
theorem tree_score_generating (t : BTree) :
    scoreGenerating t = 2 * fibPoly t.leaves + 2 * X * fibPoly (t.leaves - 1) := by
  have hsum : scoreGenerating t =
      ((outcomes t).map (fun o => (X : Poly) ^ o.score)).sum := by
    simpa [scoreGenerating, characterScore, CharacterIndex, List.get_eq_getElem] using
      (Fin.sum_univ_fun_getElem (outcomes t) (fun o => (X : Poly) ^ o.score))
  rw [hsum, profile_total, tree_profile]
  simp only
  ring

/-- Equality of generating polynomials implies equality of every score statistic. -/
theorem equidistributed_of_generating {α : Type*} [Fintype α] (f g : α → ℕ)
    (hpoly : (∑ i, (X : Poly) ^ f i) = ∑ i, (X : Poly) ^ g i) :
    ScoreEquidistributed f g := by
  intro h
  let L : Poly →+ ℝ :=
    { toFun := fun p => p.sum (fun j c => (c : ℝ) * h j)
      map_zero' := by simp
      map_add' := by
        intro p q
        apply Polynomial.sum_add_index
        · intro j
          simp
        · intro j a b
          simp [add_mul] }
  have hX (j : ℕ) : L ((X : Poly) ^ j) = h j := by
    change ((X : Poly) ^ j).sum (fun r c => (c : ℝ) * h r) = h j
    rw [X_pow_eq_monomial, Polynomial.sum_monomial_index]
    · simp
    · simp
  have hsum := congrArg L hpoly
  simpa only [map_sum, hX] using hsum

/-- This quantifies over any bijection of actual character positions, and hence
over the position bijection induced by any common taxon labeling. -/
theorem tree_score_equidistributed (t u : BTree) (hn : t.leaves = u.leaves)
    (e : CharacterIndex t ≃ CharacterIndex u) :
    ScoreEquidistributed (characterScore t) (fun i => characterScore u (e i)) := by
  apply equidistributed_of_generating
  rw [e.sum_comp (fun i => (X : Poly) ^ characterScore u i)]
  change scoreGenerating t = scoreGenerating u
  rw [tree_score_generating, tree_score_generating, hn]

/-- Pointwise truncation inequality: each character crossing the upper boundary
costs at least one; the remaining defect is nonnegative. -/
theorem threshold_defect_lower (a b k : ℕ) :
    (if a ≤ k ∧ k < b then (1 : ℝ) else 0) ≤
      (if a ≤ k then (b : ℝ) - (a : ℝ) else 0) -
        (min (b : ℝ) (k : ℝ) - min (a : ℝ) (k : ℝ)) := by
  by_cases ha : a ≤ k
  · have har : (a : ℝ) ≤ k := by exact_mod_cast ha
    by_cases hb : b ≤ k
    · have hbr : (b : ℝ) ≤ k := by exact_mod_cast hb
      simp [ha, not_lt.mpr hb, min_eq_left har, min_eq_left hbr]
    · have hkb : k < b := by omega
      have hbr : (k : ℝ) + 1 ≤ b := by
        exact_mod_cast (show k + 1 ≤ b by omega)
      rw [if_pos ⟨ha, hkb⟩, if_pos ha, min_eq_right (by linarith), min_eq_left har]
      linarith
  · have har : (k : ℝ) ≤ a := by exact_mod_cast (by omega : k ≤ a)
    by_cases hb : b ≤ k
    · have hbr : (b : ℝ) ≤ k := by exact_mod_cast hb
      simp only [ha, false_and, if_false, min_eq_left hbr, min_eq_right har]
      linarith
    · have hbr : (k : ℝ) ≤ b := by exact_mod_cast (by omega : k ≤ b)
      simp [ha, min_eq_right har, min_eq_right hbr]

/-- Finite rearrangement with an integral margin for every misplaced character. -/
theorem finite_cumulative_gap_bound {α : Type*} [Fintype α] (f g : α → ℕ)
    (h : ScoreEquidistributed f g) (k : ℕ) :
    ((thresholdCrossings f g k).card : ℝ) ≤ cumulativeGap f g k := by
  have hclip := h (fun j => min (j : ℝ) (k : ℝ))
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset α))
    (fun i _ => threshold_defect_lower (f i) (g i) k)
  simpa only [Finset.sum_sub_distrib, hclip, sub_self, sub_zero,
    Finset.sum_boole, thresholdCrossings, cumulativeGap] using hsum

theorem finite_cumulative_nonnegative {α : Type*} [Fintype α] (f g : α → ℕ)
    (h : ScoreEquidistributed f g) (k : ℕ) : 0 ≤ cumulativeGap f g k := by
  exact le_trans (Nat.cast_nonneg _) (finite_cumulative_gap_bound f g h k)

/-- Equality is equivalent to equality of the two sublevel sets, without
any connectivity assumption on the set of optimizing trees. -/
theorem finite_cumulative_eq_zero_iff {α : Type*} [Fintype α] (f g : α → ℕ)
    (h : ScoreEquidistributed f g) (k : ℕ) :
    cumulativeGap f g k = 0 ↔ ∀ i, f i ≤ k ↔ g i ≤ k := by
  classical
  constructor
  · intro hz
    have hbound := finite_cumulative_gap_bound f g h k
    rw [hz] at hbound
    have hsub : ∀ i, f i ≤ k → g i ≤ k := by
      intro i hi
      by_contra hg
      have hmem : i ∈ thresholdCrossings f g k := by
        simp [thresholdCrossings, hi, show k < g i by omega]
      have hpos : 0 < ((thresholdCrossings f g k).card : ℝ) := by
        exact_mod_cast (Finset.card_pos.mpr ⟨i, hmem⟩)
      linarith
    have hc := h (fun j => if j ≤ k then (1 : ℝ) else 0)
    simp only [Finset.sum_boole] at hc
    have hcn : (Finset.univ.filter (fun i => f i ≤ k)).card =
        (Finset.univ.filter (fun i => g i ≤ k)).card := by exact_mod_cast hc
    have hs : Finset.univ.filter (fun i => f i ≤ k) =
        Finset.univ.filter (fun i => g i ≤ k) := by
      apply Finset.eq_of_subset_of_card_le
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hsub i hi
      · omega
    intro i
    have hm := congrArg (fun s : Finset α => i ∈ s) hs
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using (iff_of_eq hm)
  · intro hm
    have hsum := h (fun j => if j ≤ k then (j : ℝ) else 0)
    have hrewrite (i : α) :
        (if f i ≤ k then (g i : ℝ) - (f i : ℝ) else 0) =
          (if g i ≤ k then (g i : ℝ) else 0) -
            (if f i ≤ k then (f i : ℝ) else 0) := by
      by_cases hf : f i ≤ k
      · simp [hf, (hm i).mp hf]
      · have hg : ¬ g i ≤ k := fun hg => hf ((hm i).mpr hg)
        simp [hf, hg]
    simp_rw [cumulativeGap, hrewrite, Finset.sum_sub_distrib, ← hsum, sub_self]

/-- Global quantitative cumulative correctness for the actual Fitch scores. -/
theorem global_cumulative_gap_bound (t u : BTree) (hn : t.leaves = u.leaves)
    (e : CharacterIndex t ≃ CharacterIndex u) (k : ℕ) :
    ((thresholdCrossings (characterScore t) (fun i => characterScore u (e i)) k).card : ℝ) ≤
      cumulativeGap (characterScore t) (fun i => characterScore u (e i)) k := by
  exact finite_cumulative_gap_bound _ _ (tree_score_equidistributed t u hn e) k

theorem global_cumulative_nonnegative (t u : BTree) (hn : t.leaves = u.leaves)
    (e : CharacterIndex t ≃ CharacterIndex u) (k : ℕ) :
    0 ≤ cumulativeGap (characterScore t) (fun i => characterScore u (e i)) k := by
  exact finite_cumulative_nonnegative _ _ (tree_score_equidistributed t u hn e) k

theorem global_cumulative_eq_zero_iff (t u : BTree) (hn : t.leaves = u.leaves)
    (e : CharacterIndex t ≃ CharacterIndex u) (k : ℕ) :
    cumulativeGap (characterScore t) (fun i => characterScore u (e i)) k = 0 ↔
      ∀ i, characterScore t i ≤ k ↔ characterScore u (e i) ≤ k := by
  exact finite_cumulative_eq_zero_iff _ _ (tree_score_equidistributed t u hn e) k

/-- Every finite nonincreasing score-weight sequence is a nonnegative mixture
of cumulative cutoffs, plus a constant weight. The identity needs no monotonicity. -/
theorem weight_layer_decomposition (w : ℕ → ℝ) (m a : ℕ) (ha : a ≤ m) :
    w a = w m + ∑ k ∈ Finset.range m, if a ≤ k then w k - w (k + 1) else 0 := by
  induction m generalizing a with
  | zero =>
    have : a = 0 := by omega
    subst a
    simp
  | succ m ih =>
    by_cases ham : a ≤ m
    · rw [Finset.sum_range_succ, if_pos ham]
      have hh := ih a ham
      linarith
    · have ham' : a = m + 1 := by omega
      subst a
      have hsum : (∑ k ∈ Finset.range m,
          if m + 1 ≤ k then w k - w (k + 1) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hk' := Finset.mem_range.mp hk
        simp [show ¬ m + 1 ≤ k by omega]
      rw [Finset.sum_range_succ, hsum]
      simp

theorem finite_weighted_decomposition {α : Type*} [Fintype α] (f g : α → ℕ)
    (h : ScoreEquidistributed f g) (w : ℕ → ℝ) (m : ℕ) (hf : ∀ i, f i ≤ m) :
    weightedGap f g w =
      ∑ k ∈ Finset.range m, (w k - w (k + 1)) * cumulativeGap f g k := by
  have htotal : (∑ i, ((g i : ℝ) - (f i : ℝ))) = 0 := by
    rw [Finset.sum_sub_distrib, ← h (fun j => (j : ℝ)), sub_self]
  calc
    weightedGap f g w = ∑ i,
        (w m + ∑ k ∈ Finset.range m, if f i ≤ k then w k - w (k + 1) else 0) *
          ((g i : ℝ) - (f i : ℝ)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← weight_layer_decomposition w m (f i) (hf i)]
    _ = w m * (∑ i, ((g i : ℝ) - (f i : ℝ))) +
        ∑ i, ∑ k ∈ Finset.range m,
          (if f i ≤ k then w k - w (k + 1) else 0) *
            ((g i : ℝ) - (f i : ℝ)) := by
      simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    _ = w m * (∑ i, ((g i : ℝ) - (f i : ℝ))) +
        ∑ k ∈ Finset.range m, (w k - w (k + 1)) * cumulativeGap f g k := by
      rw [Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      rw [cumulativeGap, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> ring
    _ = _ := by rw [htotal]; simp

theorem finite_weighted_nonnegative {α : Type*} [Fintype α] (f g : α → ℕ)
    (h : ScoreEquidistributed f g) (w : ℕ → ℝ) (hw : Antitone w)
    (m : ℕ) (hf : ∀ i, f i ≤ m) : 0 ≤ weightedGap f g w := by
  rw [finite_weighted_decomposition f g h w m hf]
  apply Finset.sum_nonneg
  intro k _
  exact mul_nonneg (sub_nonneg.mpr (hw (Nat.le_succ k)))
    (finite_cumulative_nonnegative f g h k)

theorem finite_weighted_eq_zero_iff {α : Type*} [Fintype α] (f g : α → ℕ)
    (h : ScoreEquidistributed f g) (w : ℕ → ℝ) (hw : Antitone w)
    (m : ℕ) (hf : ∀ i, f i ≤ m) :
    weightedGap f g w = 0 ↔
      ∀ k < m, w (k + 1) < w k → ∀ i, f i ≤ k ↔ g i ≤ k := by
  rw [finite_weighted_decomposition f g h w m hf,
    Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
      mul_nonneg (sub_nonneg.mpr (hw (Nat.le_succ k)))
        (finite_cumulative_nonnegative f g h k))]
  constructor
  · intro hz k hk hdrop
    have hp := hz k (Finset.mem_range.mpr hk)
    have hc : cumulativeGap f g k = 0 :=
      (mul_eq_zero.mp hp).resolve_left (ne_of_gt (sub_pos.mpr hdrop))
    exact (finite_cumulative_eq_zero_iff f g h k).mp hc
  · intro hz k hk
    by_cases hdrop : w (k + 1) < w k
    · rw [(finite_cumulative_eq_zero_iff f g h k).mpr
        (hz k (Finset.mem_range.mp hk) hdrop), mul_zero]
    · have heq : w k - w (k + 1) = 0 := by
        have hle := hw (Nat.le_succ k)
        linarith
      rw [heq, zero_mul]

theorem outcome_score_lt_leaves (t : BTree) :
    ∀ o ∈ outcomes t, o.score < t.leaves := by
  induction t with
  | leaf =>
    intro o ho
    simp only [outcomes, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl <;> simp [BTree.leaves]
  | fork l r ihl ihr =>
    intro o ho
    simp only [outcomes, List.mem_flatMap] at ho
    rcases ho with ⟨a, ha, hbo⟩
    rcases List.mem_map.mp hbo with ⟨b, hb, rfl⟩
    have hla := ihl a ha
    have hrb := ihr b hb
    have hc : fitchBump a.shade b.shade ≤ 1 := by
      cases a.shade <;> cases b.shade <;> decide
    simp only [joinOutcome, BTree.leaves]
    omega

theorem character_score_bound (t : BTree) (i : CharacterIndex t) :
    characterScore t i ≤ t.leaves := by
  exact le_of_lt (outcome_score_lt_leaves t _ (List.get_mem _ _))

/-- All nonincreasing source-score weights give global weak MP correctness. -/
theorem global_weighted_nonnegative (t u : BTree) (hn : t.leaves = u.leaves)
    (e : CharacterIndex t ≃ CharacterIndex u) (w : ℕ → ℝ) (hw : Antitone w) :
    0 ≤ weightedGap (characterScore t) (fun i => characterScore u (e i)) w := by
  exact finite_weighted_nonnegative _ _ (tree_score_equidistributed t u hn e)
    w hw t.leaves (character_score_bound t)

/-- A tie occurs exactly when every positively weighted cutoff is shared. -/
theorem global_weighted_eq_zero_iff (t u : BTree) (hn : t.leaves = u.leaves)
    (e : CharacterIndex t ≃ CharacterIndex u) (w : ℕ → ℝ) (hw : Antitone w) :
    weightedGap (characterScore t) (fun i => characterScore u (e i)) w = 0 ↔
      ∀ k < t.leaves, w (k + 1) < w k →
        ∀ i, characterScore t i ≤ k ↔ characterScore u (e i) ≤ k := by
  exact finite_weighted_eq_zero_iff _ _ (tree_score_equidistributed t u hn e)
    w hw t.leaves (character_score_bound t)

end NNIParsimony
