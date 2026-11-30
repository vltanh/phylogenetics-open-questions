import ScaledReconciliation.PrefixCriterion
import ScaledReconciliation.CellDefs

/-! Elimination of the unknown scale/root product. No feasibility or desired
reconciliation is an input hypothesis. Source-reviewed, not compiled. -/

noncomputable section
namespace ScaledReconciliation

universe u v

theorem dilationList_nonneg (pairs : List (ℝ × ℝ)) : 0 ≤ dilationList pairs := by
  induction pairs with
  | nil => exact le_rfl
  | cons p ps ih => exact ih.trans (le_max_right _ _)

/-- Exact elimination of every pairwise domination inequality. -/
theorem dilationList_le_iff (pairs : List (ℝ × ℝ)) {α : ℝ} (hα : 0 ≤ α)
    (hpositive : ∀ p ∈ pairs, 0 < p.1) :
    dilationList pairs ≤ α ↔ PairDomination pairs α := by
  revert hpositive
  induction pairs with
  | nil => intro _; simp [dilationList, PairDomination, hα]
  | cons p ps ih =>
      intro hpositive
      have hp : 0 < p.1 := hpositive p (by simp)
      have hps : ∀ q ∈ ps, 0 < q.1 := fun q hq => hpositive q (by simp [hq])
      have hr : p.2 / p.1 ≤ α ↔ p.2 ≤ α * p.1 := div_le_iff₀ hp
      simp only [dilationList, max_le_iff, hr, ih hps]
      constructor
      · rintro ⟨hpdom, hrest⟩ q hq
        rcases List.mem_cons.mp hq with hq | hq
        · simpa only [hq] using hpdom
        · exact hrest q hq
      · intro h
        exact ⟨h p (by simp), fun q hq => h q (by simp [hq])⟩

@[simp] theorem mem_offDiagonalPairs {ι : Type u} [Fintype ι] [DecidableEq ι]
    (i j : ι) : (i, j) ∈ offDiagonalPairs ι ↔ i ≠ j := by
  simp [offDiagonalPairs]

theorem distancePairs_positive {ι : Type u} {κ : Type v}
    [Fintype ι] [DecidableEq ι] (G : PrefixTree ι) (S : PrefixTree κ) (μ : ι → κ)
    (hsep : ∀ i j, i ≠ j → 0 < G.leafDistance i j) :
    ∀ p ∈ distancePairs G S μ, 0 < p.1 := by
  intro p hp
  rcases List.mem_map.mp hp with ⟨⟨i,j⟩, hij, rfl⟩
  exact hsep i j ((mem_offDiagonalPairs i j).mp hij)

/-- Off-diagonal list and the genuine all-leaf condition are equivalent. -/
theorem pairDomination_iff_leaf {ι : Type u} {κ : Type v}
    [Fintype ι] [DecidableEq ι] (G : PrefixTree ι) (S : PrefixTree κ) (μ : ι → κ)
    (α : ℝ) : PairDomination (distancePairs G S μ) α ↔
      LeafDistanceDomination G S μ α := by
  constructor
  · intro h i j
    by_cases hij : i = j
    · subst j
      simp only [PrefixTree.leafDistance, G.meet_diag, S.meet_diag]
      nlinarith
    · apply h (G.leafDistance i j, S.leafDistance (μ i) (μ j))
      exact List.mem_map.mpr ⟨(i,j), (mem_offDiagonalPairs i j).mpr hij, rfl⟩
  · intro h p hp
    rcases List.mem_map.mp hp with ⟨⟨i,j⟩, _, rfl⟩
    exact h i j

theorem leaf_domination_iff_dilation {ι : Type u} {κ : Type v}
    [Fintype ι] [DecidableEq ι] (G : PrefixTree ι) (S : PrefixTree κ) (μ : ι → κ)
    (hsep : ∀ i j, i ≠ j → 0 < G.leafDistance i j) {α : ℝ} (hα : 0 ≤ α) :
    LeafDistanceDomination G S μ α ↔ dilationList (distancePairs G S μ) ≤ α := by
  rw [← pairDomination_iff_leaf G S μ α]
  exact (dilationList_le_iff _ hα (distancePairs_positive G S μ hsep)).symm

/-- The bilinear scale/root term disappears after z = alpha*x. -/
theorem commonOffsets_iff_reference {ι : Type u} (G S : RootChart ι) (i₀ : ι)
    (α x y : ℝ) :
    CommonOffsets G S α x y ↔ ReferenceEquations G S i₀ α (α*x) y := by
  constructor
  · rintro ⟨c, hc⟩ i
    have hi := hc i
    have h₀ := hc i₀
    unfold RootChart.height at hi h₀
    dsimp
    linear_combination hi - h₀
  · intro h
    refine ⟨α * G.height x i₀ - S.height y i₀, ?_⟩
    intro i
    have hi := h i
    unfold RootChart.height
    linear_combination hi

theorem scaledAdmissible_iff {ι : Type u} (G : RootChart ι)
    {α z : ℝ} (hα : 0 < α) :
    G.ScaledAdmissible α z ↔ G.Admissible (z/α) := by
  unfold RootChart.ScaledAdmissible RootChart.Admissible
  cases G.interior <;> simp only [Bool.false_eq_true, Bool.true_eq_true, if_false, if_true]
  · constructor
    · intro hz; simp [hz]
    · intro hz
      have heq : (z / α) * α = z := div_mul_cancel₀ z hα.ne'
      rw [hz, zero_mul] at heq
      exact heq.symm
  · constructor
    · rintro ⟨hz, hu⟩
      refine ⟨div_pos hz hα, (div_lt_iff₀ hα).mpr ?_⟩
      simpa only [mul_comm] using hu
    · rintro ⟨hz, hu⟩
      have hcancel : α * (z/α) = z := by
        rw [mul_comm, div_mul_cancel₀ _ hα.ne']
      have hlow := mul_pos hα hz
      have hhigh := mul_lt_mul_of_pos_left hu hα
      rw [hcancel] at hlow hhigh
      exact ⟨hlow, hhigh⟩

theorem commonOffsets_div_iff {ι : Type u} (G S : RootChart ι) (i₀ : ι)
    {α z y : ℝ} (hα : 0 < α) :
    CommonOffsets G S α (z/α) y ↔ ReferenceEquations G S i₀ α z y := by
  have hcancel : α * (z/α) = z := by
    rw [mul_comm, div_mul_cancel₀ _ hα.ne']
  simpa only [hcancel] using commonOffsets_iff_reference G S i₀ α (z/α) y

/-- Complete chart description for actual prefix-tree reconciliations. The
height identities merely say which points in the two input root charts are
being represented; the theorem neither assumes an existing map nor its gap. -/
theorem reconciliation_cell_iff {ι : Type u} {κ : Type v}
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (G : PrefixTree ι) (S : PrefixTree κ) (μ : ι → κ)
    (GC SC : RootChart ι) (i₀ : ι)
    (hsep : ∀ i j, i ≠ j → 0 < G.leafDistance i j)
    {α z y : ℝ} (hα : 0 < α)
    (hG : ∀ i, G.height i = GC.height (z/α) i)
    (hS : ∀ i, S.height (μ i) = SC.height y i) :
    (GC.Admissible (z/α) ∧ SC.Admissible y ∧ Nonempty (Reconciliation G S μ α)) ↔
      LinearCell GC SC i₀ (distancePairs G S μ) α z y := by
  have hoff : (∃ c, EqualLeafOffsets G S μ α c) ↔
      CommonOffsets GC SC α (z/α) y := by
    constructor
    · rintro ⟨c,hc⟩
      refine ⟨c, ?_⟩
      intro i
      simpa only [hG i, hS i] using hc i
    · rintro ⟨c,hc⟩
      refine ⟨c, ?_⟩
      intro i
      simpa only [hG i, hS i] using hc i
  have hcriterion : LeafCriterion G S μ α ↔
      CommonOffsets GC SC α (z/α) y ∧ dilationList (distancePairs G S μ) ≤ α := by
    constructor
    · rintro ⟨c,hc,hd⟩
      exact ⟨hoff.mp ⟨c,hc⟩, (leaf_domination_iff_dilation G S μ hsep hα.le).mp hd⟩
    · rintro ⟨hc,hd⟩
      rcases hoff.mpr hc with ⟨c,hc⟩
      exact ⟨c,hc,(leaf_domination_iff_dilation G S μ hsep hα.le).mpr hd⟩
  rw [leaf_criterion_iff G S μ hα, hcriterion, commonOffsets_div_iff GC SC i₀ hα]
  unfold LinearCell
  constructor
  · rintro ⟨hg,hs,he,hd⟩
    exact ⟨hα, (scaledAdmissible_iff GC hα).mpr hg, hs, he, hd⟩
  · rintro ⟨_,hg,hs,he,hd⟩
    exact ⟨(scaledAdmissible_iff GC hα).mp hg, hs, he, hd⟩

end ScaledReconciliation
