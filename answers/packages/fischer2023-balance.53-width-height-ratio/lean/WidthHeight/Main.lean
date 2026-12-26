module

public import WidthHeight.TreeBounds
import all WidthHeight.Defs

public noncomputable section
namespace WidthHeight
open scoped BigOperators

theorem size_of_mem_allTrees {n : ℕ} {t : Tree} (ht : t ∈ allTrees n) : t.size = n := by
  induction n using Nat.strong_induction_on generalizing t with
  | ind n ih =>
      cases n with
      | zero => simp [allTrees] at ht
      | succ n =>
          cases n with
          | zero =>
              have he : t = Tree.leaf := by simpa [allTrees] using ht
              simp [he, Tree.size]
          | succ n =>
              rw [allTrees] at ht
              obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ht
              obtain ⟨⟨l,r⟩, hlr, rfl⟩ := Finset.mem_image.mp hi
              have hpair := Finset.mem_product.mp hlr
              have hib := i.isLt
              rw [Tree.size, ih (i.val+1) (by omega) hpair.1,
                ih (n+1-i.val) (by omega) hpair.2]
              omega

theorem cap_hist_step (M : Model) (n c h : ℕ) (hn : 2 ≤ n) (hc : 1 ≤ c) :
    (capHist M n c h : ℝ) - (capHist M n (c-1) h : ℝ) =
      ∑ t ∈ allTrees n, (if t.width = 2*c ∧ t.height = h then (t.weight M : ℝ) else 0) := by
  unfold capHist
  push_cast
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  have hsz := size_of_mem_allTrees ht
  obtain ⟨j, hj, hw⟩ := t.width_supported (by omega)
  by_cases hh : t.height = h
  · by_cases hjc : j = c
    · have hz : ¬ c ≤ c-1 := by omega
      simp [hh, hw, hjc, hz]
    · by_cases hjlt : j < c
      · have hle : 2*j ≤ 2*c := by omega
        have hpr : 2*j ≤ 2*(c-1) := by omega
        have hne : 2*j ≠ 2*c := by omega
        simp [hh, hw, hle, hpr, hne]
      · have hle : ¬ 2*j ≤ 2*c := by omega
        have hpr : ¬ 2*j ≤ 2*(c-1) := by omega
        have hne : 2*j ≠ 2*c := by omega
        simp [hh, hw, hle, hpr, hne]
  · simp [hh]

/-- Exact moments of the weighted tree law from its width caps at each height. -/
theorem raw_eq_average (M : Model) (n p : ℕ) (hn : 2 ≤ n) :
    raw M n p = average M n (fun t => t.ratio^p) := by
  unfold raw average
  congr 1
  calc
    _ = ∑ c ∈ Finset.Icc 1 (n/2), ∑ t ∈ allTrees n, ∑ h ∈ Finset.Icc 1 (n-1),
          (if t.width = 2*c ∧ t.height = h then (t.weight M : ℝ) else 0) *
            ((2*c : ℝ)/h)^p := by
      apply Finset.sum_congr rfl
      intro c hc
      simp_rw [cap_hist_step M n c _ hn (Finset.mem_Icc.mp hc).1, Finset.sum_mul]
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t ht
      have hsz := size_of_mem_allTrees ht
      have ht' : 2 ≤ t.size := by omega
      obtain ⟨c, hc, hw⟩ := t.width_supported ht'
      have hc' : c ∈ Finset.Icc 1 (n/2) := by simpa only [hsz] using hc
      have hpos := t.height_pos ht'
      have hlt := t.height_lt_size
      have hh : t.height ∈ Finset.Icc 1 (n-1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [Finset.sum_eq_single_of_mem c hc', Finset.sum_eq_single_of_mem t.height hh]
      · simp [hw, Tree.ratio, Nat.cast_mul]
      · intro h _ hne
        simp [Ne.symm hne]
      · intro d _ hne
        have hnd : t.width ≠ 2*d := by omega
        simp [hnd]

theorem moment_formula (M : Model) (n : ℕ) (hn : 2 ≤ n) :
    mean M n = raw M n 1 ∧ varR M n = raw M n 2 - (raw M n 1)^2 := by
  rw [raw_eq_average M n 1 hn, raw_eq_average M n 2 hn]
  simp only [pow_one]
  have havg : mean M n = average M n Tree.ratio := rfl
  refine ⟨havg, ?_⟩
  unfold varR
  let S₁ := ∑ t ∈ allTrees n, (t.weight M : ℝ) * t.ratio
  let S₂ := ∑ t ∈ allTrees n, (t.weight M : ℝ) * t.ratio^2
  let A : ℝ := total M n
  have hSum : (∑ t ∈ allTrees n, (t.weight M : ℝ)) = A := by simp [A,total]
  have hMean : mean M n = S₁/A := rfl
  change (∑ t ∈ allTrees n, (t.weight M : ℝ) * (t.ratio - mean M n)^2) / A =
        S₂/A - (S₁/A)^2
  have hv : (∑ t ∈ allTrees n, (t.weight M : ℝ) * (t.ratio - mean M n)^2) =
      S₂ - 2*(mean M n)*S₁ + (mean M n)^2*A := by
    rw [← hSum]
    simp only [S₁, S₂, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro t _
    ring
  rw [hv,hMean]
  by_cases hA : A = 0
  · simp [hA]
  · field_simp [hA]
    <;> ring

theorem four_leaf_caps (M : Model) (c h : ℕ) (hc : c ≤ 2) (hh : h ≤ 3) :
    capHist M 4 c h = if h = 3 ∧ 1 ≤ c then 4 else
      if h = 2 ∧ 2 ≤ c then (if M = .uniform then 1 else 2) else 0 := by
  cases M <;> interval_cases c <;> interval_cases h <;> decide +kernel

theorem four_leaf_totals : total .uniform 4 = 5 ∧ total .yule 4 = 6 := by
  decide +kernel

theorem four_leaves :
    mean .uniform 4 = 14/15 ∧ varR .uniform 4 = 64/225 ∧
    mean .yule 4 = 10/9 ∧ varR .yule 4 = 32/81 := by
  have hU := moment_formula .uniform 4 (by decide)
  have hY := moment_formula .yule 4 (by decide)
  rw [hU.1,hU.2,hY.1,hY.2]
  have hc : Finset.Icc (1:ℕ) (4/2) = {1,2} := by decide
  have hh : Finset.Icc (1:ℕ) (4-1) = {1,2,3} := by decide
  norm_num [raw, hc, hh, four_leaf_totals.1, four_leaf_totals.2]
  simp (disch := omega) [four_leaf_caps]
  norm_num

theorem uniform_transfer_four (c h : ℕ) (hc : c ≤ 2) (hh : h ≤ 3) :
    slots c h 1 3 = capHist .uniform 4 c h := by
  interval_cases c <;> interval_cases h <;> decide +kernel

private theorem mergeSort_nil_iff {α : Type*} (l : List α) (r : α → α → Bool) :
    l.mergeSort r = [] ↔ l = [] := by
  rw [← List.length_eq_zero_iff, List.length_mergeSort, List.length_eq_zero_iff]

theorem split_transfer_four (M : Model) (c h : ℕ) (hc : c ≤ 2) (hh : h ≤ 3) :
    frontier M c 14 true [4] [] h = capHist M 4 c h := by
  cases M <;> interval_cases c <;> interval_cases h <;>
    simp [frontier, branchWeight, Finset.sum_Icc_succ_top, mergeSort_nil_iff] <;> decide +kernel

end WidthHeight
