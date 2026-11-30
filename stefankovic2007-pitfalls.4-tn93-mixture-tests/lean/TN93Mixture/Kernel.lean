import TN93Mixture.Defs

noncomputable section
open scoped BigOperators

namespace TN93Mixture

theorem massR_pos {π : State → ℝ} (hπ : stationary π) : 0 < massR π := by
  exact add_pos (hπ.1 0) (hπ.1 1)

theorem massY_pos {π : State → ℝ} (hπ : stationary π) : 0 < massY π := by
  exact add_pos (hπ.1 2) (hπ.1 3)

theorem class_masses_sum {π : State → ℝ} (hπ : stationary π) :
    massR π + massY π = 1 := by
  have h := hπ.2
  norm_num [Fin.sum_univ_succ] at h
  dsimp [massR, massY]
  linarith

theorem kernel_row_sum {π : State → ℝ} (hπ : stationary π) (e : Edge) (i : State) :
    ∑ j : State, kernel π e i j = 1 := by
  have hR := ne_of_gt (massR_pos hπ)
  have hY := ne_of_gt (massY_pos hπ)
  calc
    (∑ j : State, kernel π e i j) = massR π + massY π := by
      fin_cases i <;> norm_num [kernel, Fin.sum_univ_succ]
      all_goals
        field_simp [hR, hY]
        dsimp [massR, massY]
        ring
    _ = 1 := class_masses_sum hπ

theorem detailed_balance {π : State → ℝ} (e : Edge) (i j : State) :
    π i * kernel π e i j = π j * kernel π e j i := by
  fin_cases i <;> fin_cases j <;> norm_num [kernel] <;> ring

theorem stationary_kernel {π : State → ℝ} (hπ : stationary π) (e : Edge) (j : State) :
    ∑ i : State, π i * kernel π e i j = π j := by
  simp_rw [detailed_balance]
  rw [← Finset.mul_sum, kernel_row_sum hπ]
  ring

theorem kernel_nonnegative {π : State → ℝ} (hπ : stationary π) {e : Edge}
    (he : admissible π e) (i j : State) : 0 ≤ kernel π e i j := by
  have hR := massR_pos hπ
  have hY := massY_pos hπ
  rcases he with ⟨hh₀, hh₁, hr₀, hr₁, hy₀, hy₁⟩
  have hRoff (j : State) : 0 ≤ π j / massR π * (massR π + massY π * e.h - e.r) :=
    mul_nonneg (div_nonneg (hπ.1 j).le hR.le) (sub_nonneg.mpr hr₁)
  have hYoff (j : State) : 0 ≤ π j / massY π * (massY π + massR π * e.h - e.y) :=
    mul_nonneg (div_nonneg (hπ.1 j).le hY.le) (sub_nonneg.mpr hy₁)
  have hcross (j : State) : 0 ≤ (1 - e.h) * π j :=
    mul_nonneg (by linarith) (hπ.1 j).le
  fin_cases i <;> fin_cases j <;> norm_num [kernel]
  all_goals nlinarith [hRoff 0, hRoff 1, hYoff 2, hYoff 3,
    hcross 0, hcross 1, hcross 2, hcross 3]

theorem weighted_exp_bound (R Y a b t : ℝ) (hR : 0 ≤ R) (hY : 0 ≤ Y)
    (hs : R + Y = 1) (ha : 0 ≤ a) (ht : 0 ≤ t) :
    Real.exp (-(a * R + b * Y) * t) ≤ R + Y * Real.exp (-b * t) := by
  have hj := Real.convexOn_exp.2 (Set.mem_univ (0 : ℝ))
    (Set.mem_univ (-b * t)) hR hY hs
  have hm : Real.exp (-(a * R + b * Y) * t) ≤ Real.exp (R * 0 + Y * (-b * t)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (mul_nonneg ha hR) ht]
  exact hm.trans (by simpa [smul_eq_mul] using hj)

theorem tn93_edge_admissible {π : State → ℝ} (hπ : stationary π)
    (αR αY β t : ℝ) (hαR : 0 ≤ αR) (hαY : 0 ≤ αY) (hβ : 0 ≤ β) (ht : 0 ≤ t) :
    admissible π (tn93Edge π αR αY β t) := by
  have hR := (massR_pos hπ).le
  have hY := (massY_pos hπ).le
  have hs := class_masses_sum hπ
  refine ⟨(Real.exp_pos _).le, ?_, (Real.exp_pos _).le, ?_, (Real.exp_pos _).le, ?_⟩
  · change Real.exp (-β * t) ≤ 1
    exact Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hβ ht])
  · exact weighted_exp_bound _ _ _ _ _ hR hY hs hαR ht
  · exact weighted_exp_bound _ _ _ _ _ hY hR (by linarith) hαY ht

theorem tn93_edge_strict {π : State → ℝ} (hπ : stationary π)
    (αR αY β t : ℝ) (hαR : 0 ≤ αR) (hαY : 0 ≤ αY) (hβ : 0 < β) (ht : 0 < t) :
    strictEdge π (tn93Edge π αR αY β t) := by
  refine ⟨tn93_edge_admissible hπ αR αY β t hαR hαY hβ.le ht.le,
    ?_, Real.exp_pos _, Real.exp_pos _⟩
  change Real.exp (-β * t) < 1
  exact Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos hβ ht])

theorem eigen_u {π : State → ℝ} (hπ : stationary π) (e : Edge) (i : State) :
    act π e (u π) i = e.r * u π i := by
  have hR := ne_of_gt (massR_pos hπ)
  have hA := ne_of_gt (hπ.1 0)
  have hG := ne_of_gt (hπ.1 1)
  fin_cases i <;> norm_num [act, u, kernel, Fin.sum_univ_succ]
  all_goals field_simp [hR, hA, hG] <;> ring

theorem eigen_v {π : State → ℝ} (hπ : stationary π) (e : Edge) (i : State) :
    act π e (v π) i = e.y * v π i := by
  have hY := ne_of_gt (massY_pos hπ)
  have hC := ne_of_gt (hπ.1 2)
  have hT := ne_of_gt (hπ.1 3)
  fin_cases i <;> norm_num [act, v, kernel, Fin.sum_univ_succ]
  all_goals field_simp [hY, hC, hT] <;> ring

theorem disjoint_uv (π : State → ℝ) (i : State) : u π i * v π i = 0 := by
  fin_cases i <;> norm_num [u, v]

theorem normU_pos {π : State → ℝ} (hπ : stationary π) : 0 < normU π := by
  exact add_pos (one_div_pos.mpr (hπ.1 0)) (one_div_pos.mpr (hπ.1 1))

theorem normV_pos {π : State → ℝ} (hπ : stationary π) : 0 < normV π := by
  exact add_pos (one_div_pos.mpr (hπ.1 2)) (one_div_pos.mpr (hπ.1 3))

theorem internal_moment {π : State → ℝ} (hπ : stationary π) (b : Edge) :
    (∑ i : State, ∑ j : State, π i * kernel π b i j * (u π i) ^ 2 * (v π j) ^ 2) =
      (1 - b.h) * normU π * normV π := by
  have hA := ne_of_gt (hπ.1 0)
  have hG := ne_of_gt (hπ.1 1)
  have hC := ne_of_gt (hπ.1 2)
  have hT := ne_of_gt (hπ.1 3)
  norm_num [kernel, u, v, normU, normV, Fin.sum_univ_succ]
  field_simp [hA, hG, hC, hT]
  ring

end TN93Mixture
