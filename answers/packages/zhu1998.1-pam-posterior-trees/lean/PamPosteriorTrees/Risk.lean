module

public import PamPosteriorTrees.Defs

public section

open scoped BigOperators
open PamPosteriorTrees

namespace PamPosteriorTrees

theorem joint_risk {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] (val : K → ℝ)
    (q : (I → K) → ℝ) (p : I → K → ℝ) (α d : I → ℝ)
    (_hq : MassLaw q) (hMarginal : coordinateMarginal q = p) :
    (∑ x, q x * ∑ i, α i * |d i - val (x i)|) = absoluteRisk val p α d := by
  classical
  simp only [absoluteRisk, ← hMarginal, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_fiberwise Finset.univ (fun x : I → K => x i)]
  apply Finset.sum_congr rfl
  intro a _
  simp only [coordinateMarginal, Finset.sum_mul, Finset.mul_sum]
  simp only [Finset.sum_filter]
  apply Finset.sum_congr (Finset.ext fun x => by simp)
  intro x _
  by_cases h : x i = a
  · simp [h]
    ring
  · simp [h]

theorem risk_epigraph {K : Type*} [Fintype K] (val p : K → ℝ) (hp : MassLaw p) (d : ℝ) :
    (∀ c, riskLine val p c d ≤ ∑ x, p x * |d - val x|) ∧
      ∃ c, riskLine val p c d = ∑ x, p x * |d - val x| := by
  classical
  constructor
  · intro c
    unfold riskLine
    apply Finset.sum_le_sum
    intro x _
    apply mul_le_mul_of_nonneg_left _ (hp.1 x)
    split
    · exact le_abs_self _
    · simpa using neg_le_abs (d - val x)
  · let below := Finset.univ.filter (fun x => val x ≤ d)
    by_cases h : below.Nonempty
    · obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image below val h
      refine ⟨some x, Finset.sum_congr rfl fun y _ => ?_⟩
      have hxd : val x ≤ d := (Finset.mem_filter.mp hx).2
      by_cases hyd : val y ≤ d
      · have hyx := hmax y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyd⟩)
        simp [hyx, abs_of_nonneg (sub_nonneg.mpr hyd)]
      · have hyx : ¬ val y ≤ val x := fun hy => hyd (hy.trans hxd)
        simp [hyx, abs_of_neg (sub_neg.mpr (lt_of_not_ge hyd))]
    · refine ⟨none, Finset.sum_congr rfl fun y _ => ?_⟩
      have hyd : d < val y := lt_of_not_ge fun hy =>
        h ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
      simp [abs_of_neg (sub_neg.mpr hyd)]

theorem optimal_lengths {I E K : Type*} [Fintype I] [Fintype E] [Fintype K]
    (val : K → ℝ) (p : I → K → ℝ) (α : I → ℝ) (M : ℝ)
    (path : I → Finset E) (hp : ∀ i, MassLaw (p i))
    (hα : ∀ i, 0 < α i) (hM : 0 ≤ M) (hval : ∀ x, val x ≤ M) :
    (∀ w : E → ℝ, (∀ e, 0 ≤ w e) →
      absoluteRisk val p α (treePaths path (fun e => min (w e) M)) ≤
      absoluteRisk val p α (treePaths path w)) ∧
    ∃ w : E → ℝ, (∀ e, w e ∈ Set.Icc 0 M) ∧
      ∀ u : E → ℝ, (∀ e, 0 ≤ u e) →
        absoluteRisk val p α (treePaths path w) ≤ absoluteRisk val p α (treePaths path u) := by
  classical
  have hclip (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
      absoluteRisk val p α (treePaths path (fun e => min (w e) M)) ≤
        absoluteRisk val p α (treePaths path w) := by
    unfold absoluteRisk
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hα i).le
    apply Finset.sum_le_sum
    intro a _
    apply mul_le_mul_of_nonneg_left _ ((hp i).1 a)
    unfold treePaths
    by_cases h : ∃ e ∈ path i, M < w e
    · obtain ⟨e, he, heM⟩ := h
      have hl : M ≤ ∑ e ∈ path i, min (w e) M := by
        have hh := Finset.single_le_sum (f := fun e => min (w e) M)
          (fun x _ => le_min (hw x) hM) he
        simpa [min_eq_right heM.le] using hh
      have hu : (∑ e ∈ path i, min (w e) M) ≤ ∑ e ∈ path i, w e :=
        Finset.sum_le_sum fun _ _ => min_le_left _ _
      rw [abs_of_nonneg (sub_nonneg.mpr ((hval a).trans hl)),
        abs_of_nonneg (sub_nonneg.mpr ((hval a).trans (hl.trans hu)))]
      exact sub_le_sub_right hu _
    · have heq : (∑ e ∈ path i, min (w e) M) = ∑ e ∈ path i, w e :=
        Finset.sum_congr rfl fun e he => min_eq_left (le_of_not_gt fun heM => h ⟨e, he, heM⟩)
      rw [heq]
  refine ⟨hclip, ?_⟩
  let box : Set (E → ℝ) := Set.univ.pi (fun _ => Set.Icc 0 M)
  let cost := fun w : E → ℝ => absoluteRisk val p α (treePaths path w)
  have hcompact : IsCompact box := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hnonempty : box.Nonempty := ⟨fun _ => 0, fun _ _ => ⟨le_rfl, hM⟩⟩
  have hcont : Continuous cost := by
    unfold cost absoluteRisk treePaths
    fun_prop
  obtain ⟨w, hw, hmin⟩ := hcompact.exists_isMinOn hnonempty hcont.continuousOn
  refine ⟨w, fun e => hw e (Set.mem_univ e), fun u hu => ?_⟩
  have hclipped : (fun e => min (u e) M) ∈ box :=
    fun e _ => ⟨le_min (hu e) hM, min_le_right _ _⟩
  exact (hmin hclipped).trans (hclip u hu)

end PamPosteriorTrees
