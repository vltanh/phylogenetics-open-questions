module

public import YuleOutlier.Model

open scoped BigOperators Matrix

@[expose] public section

namespace YuleOutlier

private theorem leaves_pos (t : Shape) : 0 < leaves t := by
  induction t with
  | leaf => decide
  | fork a b ia ib => simp only [leaves]; omega

private theorem mem_shapesWithin (t : Shape) (n : ℕ) (h : leaves t ≤ n) :
    t ∈ shapesWithin n := by
  induction n generalizing t with
  | zero =>
    have pos := leaves_pos t
    omega
  | succ n ih =>
    cases t with
    | leaf => simp [shapesWithin]
    | fork a b =>
      have pa := leaves_pos a
      have pb := leaves_pos b
      simp only [leaves] at h
      simp only [shapesWithin, Finset.mem_insert, Finset.mem_image, Finset.mem_product]
      exact Or.inr ⟨(a,b), ⟨ih a (by omega), ih b (by omega)⟩, rfl⟩

private theorem mem_shapes (t : Shape) (n : ℕ) : t ∈ shapes n ↔ leaves t = n := by
  simp only [shapes, Finset.mem_filter]
  exact ⟨And.right, fun h => ⟨mem_shapesWithin t n h.le, h⟩⟩

private def combShape : ℕ → Shape
  | 0 => .leaf
  | j+1 => .fork .leaf (combShape j)

private theorem leaves_combShape (j : ℕ) : leaves (combShape j) = j + 1 := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [combShape, leaves, ih]; omega

/-- A daughter toll is constant at a given leaf count exactly when it telescopes by size. -/
theorem constant_scores_are_potentials (n : ℕ) (_hn : 2 ≤ n)
    (w : ℕ → ℕ → ℝ) :
    (∃ c : ℝ, ∀ t ∈ shapes n, daughterScore w t = c) ↔
      ∃ g : ℕ → ℝ, g 1 = 0 ∧
        ∀ i j : ℕ, 0 < i → i ≤ j → i + j ≤ n →
          w i j = g (i + j) - g i - g j := by
  constructor
  · rintro ⟨c, hc⟩
    have same (t u : Shape) (equal : leaves t = leaves u) (within : leaves t ≤ n) :
        daughterScore w t = daughterScore w u := by
      by_cases h : leaves t = n
      · exact (hc t ((mem_shapes t n).mpr h)).trans
          (hc u ((mem_shapes u n).mpr (equal.symm.trans h))).symm
      let extra := combShape (n - leaves t - 1)
      have he : leaves extra = n - leaves t := by
        dsimp [extra]
        rw [leaves_combShape]
        omega
      have left : Shape.fork t extra ∈ shapes n := (mem_shapes _ _).mpr (by
        simp only [leaves, he]
        omega)
      have right : Shape.fork u extra ∈ shapes n := (mem_shapes _ _).mpr (by
        simp only [leaves, he]
        omega)
      have heq := (hc _ left).trans (hc _ right).symm
      simp only [daughterScore, equal] at heq
      linarith
    let g (m : ℕ) := daughterScore w (combShape (m - 1))
    have exactSize {m : ℕ} (hm : 0 < m) : leaves (combShape (m - 1)) = m := by
      rw [leaves_combShape]
      omega
    refine ⟨g, rfl, ?_⟩
    intro i j hi order within
    have hj : 0 < j := by omega
    let a := combShape (i - 1)
    let b := combShape (j - 1)
    have sizeA : leaves a = i := exactSize hi
    have sizeB : leaves b = j := exactSize hj
    have h := same (.fork a b) (combShape (i + j - 1)) (by
      simp only [leaves, sizeA, sizeB, exactSize (show 0 < i + j by omega)]) (by
      simpa [leaves, sizeA, sizeB] using within)
    change daughterScore w a + daughterScore w b +
      w (min (leaves a) (leaves b)) (max (leaves a) (leaves b)) = g (i + j) at h
    rw [sizeA, sizeB, min_eq_left order, max_eq_right order] at h
    change g i + g j + w i j = g (i + j) at h
    linarith
  · rintro ⟨g, base, toll⟩
    have telescopes (t : Shape) (bound : leaves t ≤ n) :
        daughterScore w t = g (leaves t) := by
      induction t with
      | leaf => exact base.symm
      | fork a b ia ib =>
        have pa := leaves_pos a
        have pb := leaves_pos b
        have ha : leaves a ≤ n := by simp only [leaves] at bound; omega
        have hb : leaves b ≤ n := by simp only [leaves] at bound; omega
        simp only [daughterScore, leaves, ia ha, ib hb]
        rcases le_total (leaves a) (leaves b) with order | order
        · rw [min_eq_left order, max_eq_right order, toll _ _ pa order bound]
          ring
        · rw [min_eq_right order, max_eq_left order,
            toll _ _ pb order (by simpa [leaves, Nat.add_comm] using bound),
            Nat.add_comm (leaves b) (leaves a)]
          ring
    exact ⟨g n, fun t ht => by
      have h := (mem_shapes t n).mp ht
      simpa [h] using telescopes t h.le⟩

/-- Once two total sizes lie above the cutoff, a truncated constant-score toll vanishes. -/
theorem truncated_toll_zero (k : ℕ) (hk : 2 ≤ k) (w : ℕ → ℕ → ℝ) (g : ℕ → ℝ)
    (base : g 1 = 0)
    (potential : ∀ i j : ℕ, 0 < i → i ≤ j → i + j ≤ k + 2 →
      w i j = g (i + j) - g i - g j)
    (zeroLarge : ∀ i j, 0 < i → i ≤ j → k < i + j → w i j = 0) :
    ∀ i j, 0 < i → i ≤ j → i + j ≤ k → w i j = 0 := by
  have large (i j : ℕ) (hi : 0 < i) (hj : 0 < j) (total : k < i + j ∧ i + j ≤ k + 2) :
      g (i + j) = g i + g j := by
    rcases le_total i j with order | order
    · have a := potential i j hi order total.2
      rw [zeroLarge i j hi order total.1] at a
      linarith
    · have a := potential j i hj order (by omega)
      rw [zeroLarge j i hj order (by omega), Nat.add_comm j i] at a
      linarith
  have upper : g (k + 2) = g (k + 1) := by
    have a := large 1 (k + 1) (by omega) (by omega) (by omega)
    rwa [show 1 + (k + 1) = k + 2 by omega, base, zero_add] at a
  have consecutive (j : ℕ) (lo : 1 ≤ j) (hi : j ≤ k) : g (j + 1) = g j := by
    let i := k + 1 - j
    have a := large i j (by dsimp [i]; omega) (by omega) (by dsimp [i]; omega)
    have b := large i (j + 1) (by dsimp [i]; omega) (by omega) (by dsimp [i]; omega)
    rw [show i + j = k + 1 by dsimp [i]; omega] at a
    rw [show i + (j + 1) = k + 2 by dsimp [i]; omega, upper] at b
    linarith
  have zeroThrough (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ k) : g j = 0 := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases hj : j = 0
      · simp [hj, base]
      · rw [consecutive j (by omega) (by omega), ih (by omega) (by omega)]
  intro i j hi ij total
  rw [potential i j hi ij (by omega), zeroThrough (i + j) (by omega) total,
    zeroThrough i (by omega) (by omega), zeroThrough j (by omega) (by omega)]
  ring

private def splitShapes (n i : ℕ) : Finset Shape :=
  ((shapes i) ×ˢ (shapes (n - i))).image fun p => .fork p.1 p.2

private theorem splitShapes_mem (n i : ℕ) (t : Shape) :
    t ∈ splitShapes n i ↔ ∃ a b, leaves a = i ∧ leaves b = n - i ∧ Shape.fork a b = t := by
  unfold splitShapes
  simp only [Finset.mem_image, Finset.mem_product, mem_shapes, Prod.exists]
  grind

private theorem shapes_partition (n : ℕ) (hn : 2 ≤ n) :
    shapes n = (Finset.Icc 1 (n - 1)).biUnion (splitShapes n) := by
  ext t
  simp only [mem_shapes, Finset.mem_biUnion, Finset.mem_Icc, splitShapes_mem]
  constructor
  · intro ht
    cases t with
    | leaf => simp [leaves] at ht; omega
    | fork a b =>
      have pa := leaves_pos a
      have pb := leaves_pos b
      simp only [leaves] at ht
      exact ⟨leaves a, ⟨by omega, by omega⟩, a,b, rfl, by omega, rfl⟩
  · rintro ⟨i, ⟨h1,h2⟩, a,b,ha,hb,rfl⟩
    simp only [leaves, ha, hb]
    omega

private theorem fork_injective : Function.Injective (fun p : Shape × Shape => Shape.fork p.1 p.2) := by
  intro a b h
  exact Prod.ext (Shape.fork.inj h).1 (Shape.fork.inj h).2

/-- Summing over Yule shapes partitions the nonlinear statistic by its root split. -/
theorem sum_shapes_fork (n : ℕ) (hn : 2 ≤ n) (f : Shape → ℝ) :
    (∑ t ∈ shapes n, f t) =
      ∑ i ∈ Finset.Icc 1 (n - 1), ∑ a ∈ shapes i, ∑ b ∈ shapes (n - i), f (.fork a b) := by
  rw [shapes_partition n hn, Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro i _
    rw [splitShapes, Finset.sum_image fork_injective.injOn, Finset.sum_product]
  · intro i _ j _ hne
    change Disjoint (splitShapes n i) (splitShapes n j)
    rw [Finset.disjoint_left]
    intro t hi hj
    obtain ⟨a,b,ha,_,he⟩ := (splitShapes_mem n i t).mp hi
    obtain ⟨u,v,hu,_,hf⟩ := (splitShapes_mem n j t).mp hj
    have h := (Shape.fork.inj (he.trans hf.symm)).1
    exact hne (ha.symm.trans (by simpa [h] using hu))

/-- The plane shapes of any positive leaf count have total Yule probability one. -/
theorem yule_normalizes (n : ℕ) (hn : 0 < n) : probability n (fun _ => True) = 1 := by
  classical
  simp only [probability, Finset.filter_true]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases one : n = 1
    · subst n
      have shapes_one : shapes 1 = {Shape.leaf} := by
        ext t
        cases t with
        | leaf => simp [mem_shapes, leaves]
        | fork a b =>
          have pa := leaves_pos a
          have pb := leaves_pos b
          simp only [mem_shapes, leaves, Finset.mem_singleton]
          exact iff_of_false (by omega) (by simp)
      simp [shapes_one, yuleMass]
    · have h2 : 2 ≤ n := by omega
      rw [sum_shapes_fork n h2]
      have norm (i : ℕ) (hi : i ∈ Finset.Icc 1 (n - 1)) :
          ∑ a ∈ shapes i, ∑ b ∈ shapes (n - i), yuleMass (.fork a b) = 1 / ((n : ℝ) - 1) := by
        have hi1 := (Finset.mem_Icc.mp hi).1
        have hi2 := (Finset.mem_Icc.mp hi).2
        have small1 : i < n := by omega
        have small2 : n - i < n := by omega
        have nz1 : 0 < i := by omega
        have nz2 : 0 < n - i := by omega
        calc
          _ = ∑ a ∈ shapes i, ∑ b ∈ shapes (n - i),
              yuleMass a * yuleMass b / ((n : ℝ) - 1) := by
            apply Finset.sum_congr rfl
            intro a ha
            apply Finset.sum_congr rfl
            intro b hb
            rw [yuleMass, (mem_shapes a i).mp ha, (mem_shapes b (n - i)).mp hb,
              Nat.cast_sub (hi2.trans (Nat.sub_le _ _))]
            congr 2
            ring
          _ = _ := by
            simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum,
              ih i small1 nz1, ih (n-i) small2 nz2, one_mul]
      rw [Finset.sum_congr rfl norm]
      have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
      simp [Nat.card_Icc, Nat.cast_sub (show 1 ≤ n by omega), div_eq_mul_inv,
        (sub_ne_zero.mpr (ne_of_gt hn1))]

private theorem mass_positive (t : Shape) : 0 < yuleMass t := by
  induction t with
  | leaf => norm_num [yuleMass]
  | fork a b ia ib =>
    unfold yuleMass
    have pa := leaves_pos a
    have pb := leaves_pos b
    have ha : (1 : ℝ) ≤ leaves a := by exact_mod_cast pa
    have hb : (1 : ℝ) ≤ leaves b := by exact_mod_cast pb
    exact div_pos (mul_pos ia ib) (by linarith)

/-- The Yule root-split recurrence evaluates the expectation of any finite shape statistic. -/
theorem exact_root_expectation (n : ℕ) (hn : 2 ≤ n) (f : Shape → ℝ) :
    (∑ t ∈ shapes n, yuleMass t * f t) =
      (∑ i ∈ Finset.Icc 1 (n - 1), ∑ a ∈ shapes i, ∑ b ∈ shapes (n - i),
        yuleMass a * yuleMass b * f (.fork a b)) / ((n : ℝ) - 1) := by
  rw [sum_shapes_fork n hn]
  simp only [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  rw [yuleMass, (mem_shapes a i).mp ha, (mem_shapes b (n-i)).mp hb]
  have hbound : i ≤ n := (Finset.mem_Icc.mp hi).2.trans (Nat.sub_le _ _)
  rw [Nat.cast_sub hbound]
  have hden : (i : ℝ) + ((n : ℝ) - i) - 1 = (n : ℝ) - 1 := by ring
  rw [hden]
  ring

/-- A statistic has zero Yule variance exactly when it is constant on the shape set. -/
theorem variance_zero_iff_constant (n : ℕ) (hn : 0 < n) (f : Shape → ℝ) :
    (∑ t ∈ shapes n, yuleMass t * (f t - ∑ u ∈ shapes n, yuleMass u * f u) ^ 2) = 0 ↔
      ∃ c, ∀ t ∈ shapes n, f t = c := by
  let expected := ∑ u ∈ shapes n, yuleMass u * f u
  change (∑ t ∈ shapes n, yuleMass t * (f t - expected) ^ 2) = 0 ↔ _
  constructor
  · intro h
    refine ⟨expected, ?_⟩
    intro t ht
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun shape _ =>
      mul_nonneg (mass_positive shape).le (sq_nonneg (f shape - expected)))).mp h t ht
    have hz' := (mul_eq_zero.mp hz).resolve_left (mass_positive t).ne'
    rw [pow_two] at hz'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz').elim id id)
  · rintro ⟨c, hc⟩
    have total : ∑ t ∈ shapes n, yuleMass t = 1 := by
      simpa [probability] using yule_normalizes n hn
    have he : expected = c := by
      change ∑ t ∈ shapes n, yuleMass t * f t = c
      calc
        _ = ∑ t ∈ shapes n, yuleMass t * c := Finset.sum_congr rfl fun t ht => by rw [hc t ht]
        _ = _ := by rw [← Finset.sum_mul, total, one_mul]
    exact Finset.sum_eq_zero fun t ht => by simp [he, hc t ht]

private theorem probability_mono (n : ℕ) {a b : Shape → Prop}
    (h : ∀ t ∈ shapes n, a t → b t) : probability n a ≤ probability n b := by
  classical
  unfold probability
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun t _ _ => (mass_positive t).le)
  intro t ht
  obtain ⟨member, ha⟩ := Finset.mem_filter.mp ht
  exact Finset.mem_filter.mpr ⟨member, h t member ha⟩

/-- The inclusive exact null tail is a valid finite-sample p-value. -/
theorem exact_upper_tail_valid (n : ℕ) (_hn : 0 < n) (q : Shape → ℝ)
    (alpha : ℝ) (ha : alpha ∈ Set.Icc 0 1) :
    probability n (fun t => upperTail n q t ≤ alpha) ≤ alpha := by
  classical
  let R := (shapes n).filter fun t => upperTail n q t ≤ alpha
  by_cases h : R.Nonempty
  · obtain ⟨v, hv, least⟩ := Finset.exists_min_image R q h
    have hmono := probability_mono n
      (a := fun t => upperTail n q t ≤ alpha) (b := fun t => q v ≤ q t)
      fun t ht ha => least t (Finset.mem_filter.mpr ⟨ht, ha⟩)
    exact hmono.trans (Finset.mem_filter.mp hv).2
  · have empty : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    change ∑ t ∈ R, yuleMass t ≤ alpha
    simpa [empty] using ha.1

end YuleOutlier
