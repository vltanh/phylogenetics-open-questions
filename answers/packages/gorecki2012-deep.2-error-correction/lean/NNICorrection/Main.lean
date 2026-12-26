module
public import NNICorrection.Defs

@[expose] public section

namespace NNICorrection.Tree

variable {α : Type*} [DecidableEq α]

private theorem min_eq_or (a b : ℤ) : min a b = a ∨ min a b = b := by
  rcases le_total a b with h | h
  · exact Or.inl (min_eq_left h)
  · exact Or.inr (min_eq_right h)

private theorem min_translate (a b d : ℤ) :
    min (a + d) (b + d) = min a b + d := by
  by_cases h : a ≤ b
  · rw [min_eq_left h, min_eq_left (by omega : a + d ≤ b + d)]
  · rw [min_eq_right (by omega : b ≤ a),
      min_eq_right (by omega : b + d ≤ a + d)]

private theorem cost_replace (φ : LocalCost α) (x y z : Tree α)
    (h : leaves z = leaves y) :
    cost φ (.node x z) = cost φ (.node x y) + (cost φ z - cost φ y) := by
  simp only [cost, h]
  ring

/-- Exterior replacement, for arbitrary arm sizes and arbitrary local set costs. -/
theorem armMin_exterior (φ : LocalCost α) (x y z : NNICorrection.Tree α)
    (h : leaves z = leaves y) :
    armMin φ x z = armMin φ x y + (cost φ z - cost φ y) := by
  induction x generalizing y z with
  | leaf a =>
      simpa only [armMin] using cost_replace φ (.leaf a) y z h
  | node a b ia ib =>
      have ha : leaves (.node b z) = leaves (.node b y) := by simp only [leaves, h]
      have hb : leaves (.node a z) = leaves (.node a y) := by simp only [leaves, h]
      have da : cost φ (.node b z) - cost φ (.node b y) = cost φ z - cost φ y := by
        rw [cost_replace φ b y z h]
        ring
      have db : cost φ (.node a z) - cost φ (.node a y) = cost φ z - cost φ y := by
        rw [cost_replace φ a y z h]
        ring
      simp only [armMin]
      rw [ia (.node b y) (.node b z) ha, ib (.node a y) (.node a z) hb,
        da, db, cost_replace φ (.node a b) y z h, min_translate, min_translate]

theorem shifted_eq_armMin (φ : LocalCost α) (x y z : Tree α)
    (h : leaves z = leaves y) : shifted φ x y z = armMin φ x z := by
  rw [armMin_exterior φ x y z h]
  unfold shifted
  ring

theorem armMin_le_cost (φ : LocalCost α) (x y r : Tree α)
    (hr : r ∈ armRoots x y) : armMin φ x y ≤ cost φ r := by
  induction x generalizing y r with
  | leaf a =>
      simp only [armRoots, List.mem_singleton] at hr
      subst r
      exact le_rfl
  | node a b ia ib =>
      simp only [armRoots, List.mem_cons, List.mem_append] at hr
      rcases hr with hr | hr | hr
      · subst r
        exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (ia _ _ hr))
      · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (ib _ _ hr))

theorem armMin_attained (φ : LocalCost α) (x y : Tree α) :
    ∃ r ∈ armRoots x y, cost φ r = armMin φ x y := by
  induction x generalizing y with
  | leaf a => exact ⟨.node (.leaf a) y, by simp [armRoots], rfl⟩
  | node a b ia ib =>
      rcases min_eq_or (cost φ (.node (.node a b) y))
        (min (armMin φ a (.node b y)) (armMin φ b (.node a y))) with h0 | h0
      · exact ⟨.node (.node a b) y, by simp [armRoots], h0.symm⟩
      · rcases min_eq_or (armMin φ a (.node b y)) (armMin φ b (.node a y)) with h1 | h1
        · obtain ⟨r, hr, hc⟩ := ia (.node b y)
          refine ⟨r, ?_, ?_⟩
          · simp only [armRoots, List.mem_cons, List.mem_append]
            exact Or.inr (Or.inl hr)
          · exact hc.trans (h0.trans h1).symm

        · obtain ⟨r, hr, hc⟩ := ib (.node a y)
          refine ⟨r, ?_, ?_⟩
          · simp only [armRoots, List.mem_cons, List.mem_append]
            exact Or.inr (Or.inr hr)
          · exact hc.trans (h0.trans h1).symm

/-- A minimum is both attained by an actual rooting and below every rooting. -/
theorem arm_minimum (φ : LocalCost α) (x y : NNICorrection.Tree α) :
    ∃ r ∈ armRoots x y, cost φ r = armMin φ x y ∧
      ∀ t ∈ armRoots x y, armMin φ x y ≤ cost φ t := by
  obtain ⟨r, hr, hc⟩ := armMin_attained φ x y
  exact ⟨r, hr, hc, fun t ht => armMin_le_cost φ x y t ht⟩

theorem armRoots_leaves (x y r : Tree α) (hr : r ∈ armRoots x y) :
    leaves r = leaves x ∪ leaves y := by
  induction x generalizing y r with
  | leaf a =>
      simp only [armRoots, List.mem_singleton] at hr
      subst r
      rfl
  | node a b ia ib =>
      simp only [armRoots, List.mem_cons, List.mem_append] at hr
      rcases hr with hr | hr | hr
      · subst r
        rfl
      · rw [ia _ _ hr]
        simp only [leaves]
        ac_rfl
      · rw [ib _ _ hr]
        simp only [leaves]
        ac_rfl

theorem armRoots_length (x y : NNICorrection.Tree α) :
    (armRoots x y).length + 1 = 2 * leafCount x := by
  induction x generalizing y with
  | leaf a => simp [armRoots, leafCount]
  | node a b ia ib =>
      have ha := ia (.node b y)
      have hb := ib (.node a y)
      simp only [armRoots, List.length_cons, List.length_append, leafCount]
      omega

theorem edgeRoots_length (a b : NNICorrection.Tree α) :
    (edgeRoots a b).length + 3 = 2 * (leafCount a + leafCount b) := by
  have ha := armRoots_length a b
  have hb := armRoots_length b a
  simp only [edgeRoots, List.length_cons, List.length_append, List.length_tail]
  omega

/-- The center and four arm lists are literal edge-root cases, not score states. -/
theorem mem_four_roots (a b c d r : NNICorrection.Tree α) :
    r ∈ edgeRoots (.node a b) (.node c d) ↔
      r = .node (.node a b) (.node c d) ∨
      r ∈ armRoots a (.node b (.node c d)) ∨
      r ∈ armRoots b (.node a (.node c d)) ∨
      r ∈ armRoots c (.node d (.node a b)) ∨
      r ∈ armRoots d (.node c (.node a b)) := by
  simp [edgeRoots, armRoots, or_assoc]

private theorem min5_le (a b c d e : ℤ) :
    min5 a b c d e ≤ a ∧ min5 a b c d e ≤ b ∧
    min5 a b c d e ≤ c ∧ min5 a b c d e ≤ d ∧ min5 a b c d e ≤ e := by
  unfold min5
  have h0 := min_le_right a (min b (min c (min d e)))
  have h1 := le_trans h0 (min_le_right b (min c (min d e)))
  have h2 := le_trans h1 (min_le_right c (min d e))
  exact ⟨min_le_left _ _, le_trans h0 (min_le_left _ _),
    le_trans h1 (min_le_left _ _), le_trans h2 (min_le_left _ _),
    le_trans h2 (min_le_right _ _)⟩

private theorem min5_cases (a b c d e : ℤ) :
    min5 a b c d e = a ∨ min5 a b c d e = b ∨
    min5 a b c d e = c ∨ min5 a b c d e = d ∨ min5 a b c d e = e := by
  unfold min5
  rcases min_eq_or a (min b (min c (min d e))) with h0 | h0
  · exact Or.inl h0
  · rcases min_eq_or b (min c (min d e)) with h1 | h1
    · exact Or.inr (Or.inl (h0.trans h1))
    · rcases min_eq_or c (min d e) with h2 | h2
      · exact Or.inr (Or.inr (Or.inl (h0.trans (h1.trans h2))))
      · rcases min_eq_or d e with h3 | h3
        · exact Or.inr (Or.inr (Or.inr (Or.inl (h0.trans (h1.trans (h2.trans h3))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (h0.trans (h1.trans (h2.trans h3))))))

theorem fourMin_le_cost (φ : LocalCost α) (a b c d r : Tree α)
    (hr : r ∈ edgeRoots (.node a b) (.node c d)) : fourMin φ a b c d ≤ cost φ r := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := min5_le
    (cost φ (.node (.node a b) (.node c d)))
    (armMin φ a (.node b (.node c d))) (armMin φ b (.node a (.node c d)))
    (armMin φ c (.node d (.node a b))) (armMin φ d (.node c (.node a b)))
  rcases (mem_four_roots a b c d r).mp hr with hr | hr | hr | hr | hr
  · subst r
    exact h0
  · exact le_trans h1 (armMin_le_cost φ _ _ _ hr)
  · exact le_trans h2 (armMin_le_cost φ _ _ _ hr)
  · exact le_trans h3 (armMin_le_cost φ _ _ _ hr)
  · exact le_trans h4 (armMin_le_cost φ _ _ _ hr)

theorem fourMin_attained (φ : LocalCost α) (a b c d : Tree α) :
    ∃ r ∈ edgeRoots (.node a b) (.node c d), cost φ r = fourMin φ a b c d := by
  have h := min5_cases (cost φ (.node (.node a b) (.node c d)))
    (armMin φ a (.node b (.node c d))) (armMin φ b (.node a (.node c d)))
    (armMin φ c (.node d (.node a b))) (armMin φ d (.node c (.node a b)))
  change fourMin φ a b c d = _ ∨ fourMin φ a b c d = _ ∨
    fourMin φ a b c d = _ ∨ fourMin φ a b c d = _ ∨ fourMin φ a b c d = _ at h
  rcases h with h | h | h | h | h
  · exact ⟨.node (.node a b) (.node c d),
      (mem_four_roots a b c d _).mpr (Or.inl rfl), h.symm⟩
  · obtain ⟨r, hr, hc⟩ := armMin_attained φ a (.node b (.node c d))
    exact ⟨r, (mem_four_roots a b c d r).mpr (Or.inr (Or.inl hr)), hc.trans h.symm⟩
  · obtain ⟨r, hr, hc⟩ := armMin_attained φ b (.node a (.node c d))
    exact ⟨r, (mem_four_roots a b c d r).mpr (Or.inr (Or.inr (Or.inl hr))), hc.trans h.symm⟩
  · obtain ⟨r, hr, hc⟩ := armMin_attained φ c (.node d (.node a b))
    exact ⟨r, (mem_four_roots a b c d r).mpr (Or.inr (Or.inr (Or.inr (Or.inl hr)))),
      hc.trans h.symm⟩
  · obtain ⟨r, hr, hc⟩ := armMin_attained φ d (.node c (.node a b))
    exact ⟨r, (mem_four_roots a b c d r).mpr (Or.inr (Or.inr (Or.inr (Or.inr hr)))),
      hc.trans h.symm⟩

/-- Five-way attained optimum over all edges of a genuine four-arm tree. -/
theorem four_minimum (φ : LocalCost α) (a b c d : NNICorrection.Tree α) :
    ∃ r ∈ edgeRoots (.node a b) (.node c d),
      cost φ r = fourMin φ a b c d ∧
      ∀ t ∈ edgeRoots (.node a b) (.node c d), fourMin φ a b c d ≤ cost φ t := by
  obtain ⟨r, hr, hc⟩ := fourMin_attained φ a b c d
  exact ⟨r, hr, hc, fun t ht => fourMin_le_cost φ a b c d t ht⟩

theorem nniOracle_eq_fourMin (φ : LocalCost α) (a b c d : NNICorrection.Tree α) :
    nniOracle φ a b c d = fourMin φ a c b d := by
  have ha : leaves (.node c (.node b d)) = leaves (.node b (.node c d)) := by
    simp only [leaves]
    ac_rfl
  have hc : leaves (.node a (.node b d)) = leaves (.node d (.node a b)) := by
    simp only [leaves]
    ac_rfl
  have hb : leaves (.node d (.node a c)) = leaves (.node a (.node c d)) := by
    simp only [leaves]
    ac_rfl
  have hd : leaves (.node b (.node a c)) = leaves (.node c (.node a b)) := by
    simp only [leaves]
    ac_rfl
  unfold nniOracle fourMin
  rw [shifted_eq_armMin φ a _ _ ha, shifted_eq_armMin φ c _ _ hc,
    shifted_eq_armMin φ b _ _ hb, shifted_eq_armMin φ d _ _ hd]

/-- Exact simultaneous one-NNI correction and free-root optimization. -/
theorem nni_optimal (φ : LocalCost α) (a b c d : NNICorrection.Tree α) :
    ∃ r ∈ edgeRoots (.node a c) (.node b d),
      cost φ r = nniOracle φ a b c d ∧
      ∀ t ∈ edgeRoots (.node a c) (.node b d), nniOracle φ a b c d ≤ cost φ t := by
  rw [nniOracle_eq_fourMin]
  exact four_minimum φ a c b d

theorem four_root_leaves (a b c d r : Tree α)
    (hr : r ∈ edgeRoots (.node a b) (.node c d)) :
    leaves r = leaves (.node (.node a b) (.node c d)) := by
  rcases (mem_four_roots a b c d r).mp hr with hr | hr | hr | hr | hr
  · subst r
    rfl
  all_goals
    rw [armRoots_leaves _ _ _ hr]
    simp only [leaves]
    ac_rfl

/-- Taxon-dependent baseline corrections preserve the oracle and its witness. -/
theorem normalized_nni_optimal (φ : LocalCost α) (offset : Finset α → ℤ)
    (a b c d : NNICorrection.Tree α) :
    let v := nniOracle φ a b c d - offset (leaves (.node (.node a c) (.node b d)))
    ∃ r ∈ edgeRoots (.node a c) (.node b d),
      normalizedCost φ offset r = v ∧
      ∀ t ∈ edgeRoots (.node a c) (.node b d), v ≤ normalizedCost φ offset t := by
  dsimp only
  obtain ⟨r, hr, hc, hmin⟩ := nni_optimal φ a b c d
  refine ⟨r, hr, ?_, ?_⟩
  · unfold normalizedCost
    rw [four_root_leaves a c b d r hr, hc]
  · intro t ht
    unfold normalizedCost
    rw [four_root_leaves a c b d t ht]
    exact sub_le_sub_right (hmin t ht) _

theorem commonPrefix_sym (p q : List Bool) : commonPrefix p q = commonPrefix q p := by
  induction p generalizing q with
  | nil => cases q <;> rfl
  | cons a p ih =>
      cases q with
      | nil => rfl
      | cons b q =>
          by_cases h : a = b
          · subst b
            simpa only [commonPrefix, if_pos rfl, if_true] using congrArg (List.cons a) (ih q)
          · simp only [commonPrefix, if_neg h, if_neg (Ne.symm h)]

theorem pathDistance_sym (w : List Bool → ℤ) (p q : List Bool) :
    pathDistance w p q = pathDistance w q p := by
  unfold pathDistance
  rw [commonPrefix_sym p q]
  ring

theorem speciesPairCost_sym (s : Tree α) (w : List Bool → ℤ) (x y : Finset α) :
    speciesPairCost s w x y = speciesPairCost s w y x := by
  exact pathDistance_sym w (lcaPath s x) (lcaPath s y)

theorem species_cost_swap (s : Tree α) (w : List Bool → ℤ) (a b : Tree α) :
    cost (speciesPairCost s w) (.node a b) = cost (speciesPairCost s w) (.node b a) := by
  simp only [cost]
  rw [speciesPairCost_sym s w (leaves a) (leaves b)]
  ring

/-- Literal rooted-species specialization, including integer branch weights. -/
theorem species_nni_optimal (s : NNICorrection.Tree α) (w : List Bool → ℤ)
    (a b c d : NNICorrection.Tree α) :
    let φ := speciesPairCost s w
    ∃ r ∈ edgeRoots (.node a c) (.node b d),
      cost φ r = nniOracle φ a b c d ∧
      ∀ t ∈ edgeRoots (.node a c) (.node b d), nniOracle φ a b c d ≤ cost φ t := by
  exact nni_optimal (speciesPairCost s w) a b c d

/-- Weak-edge masks and penalties reduce to choosing among the attained oracles. -/
theorem penalized_selection {ι : Type*} [DecidableEq ι]
    (allowed : Finset ι) (roots : ι → List (NNICorrection.Tree α)) (φ : LocalCost α)
    (value penalty : ι → ℤ) (i : ι)
    (hwin : PenalizedWinner allowed value penalty i)
    (hvalues : ∀ j ∈ allowed, ∃ r ∈ roots j,
      cost φ r = value j ∧ ∀ t ∈ roots j, value j ≤ cost φ t) :
    ∃ r ∈ roots i, cost φ r = value i ∧
      ∀ j ∈ allowed, ∀ t ∈ roots j, cost φ r + penalty i ≤ cost φ t + penalty j := by
  obtain ⟨hi, hwin⟩ := hwin
  obtain ⟨r, hr, hc, _⟩ := hvalues i hi
  refine ⟨r, hr, hc, ?_⟩
  intro j hj t ht
  obtain ⟨_, _, _, hmin⟩ := hvalues j hj
  have h0 := hwin j hj
  have h1 := hmin t ht
  omega

end NNICorrection.Tree
