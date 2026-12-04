import EvolutionaryDistortion.Calibration

noncomputable section
open Set
open scoped Topology
namespace EvolutionaryDistortion

private theorem oddExtension_add (g : ℝ → ℝ)
    (hadd : ∀ x y, 0 ≤ x → 0 ≤ y → g (x+y) = g x+g y) (x y : ℝ) :
    oddExtension g (x+y) = oddExtension g x+oddExtension g y := by
  by_cases hx : 0 ≤ x
  · by_cases hy : 0 ≤ y
    · simpa [oddExtension, hx, hy, add_nonneg hx hy] using hadd x y hx hy
    · have hny : 0 ≤ -y := by linarith
      by_cases hxy : 0 ≤ x+y
      · have h := hadd (x+y) (-y) hxy hny
        have heq : x+y+-y = x := by ring
        rw [heq] at h
        simp only [oddExtension, if_pos hx, if_neg hy, if_pos hxy]
        linarith
      · have hnxy : 0 ≤ -(x+y) := by linarith
        have h := hadd x (-(x+y)) hx hnxy
        have heq : x+-(x+y) = -y := by ring
        rw [heq] at h
        simp only [oddExtension, if_pos hx, if_neg hy, if_neg hxy]
        linarith
  · have hnx : 0 ≤ -x := by linarith
    by_cases hy : 0 ≤ y
    · by_cases hxy : 0 ≤ x+y
      · have h := hadd (x+y) (-x) hxy hnx
        have heq : x+y+-x = y := by ring
        rw [heq] at h
        simp only [oddExtension, if_neg hx, if_pos hy, if_pos hxy]
        linarith
      · have hnxy : 0 ≤ -(x+y) := by linarith
        have h := hadd y (-(x+y)) hy hnxy
        have heq : y+-(x+y) = -x := by ring
        rw [heq] at h
        simp only [oddExtension, if_neg hx, if_pos hy, if_neg hxy]
        linarith
    · have hny : 0 ≤ -y := by linarith
      have hxy : ¬0 ≤ x+y := by linarith
      have h := hadd (-x) (-y) hnx hny
      have heq : -x+-y = -(x+y) := by ring
      rw [heq] at h
      simp only [oddExtension, if_neg hx, if_neg hy, if_neg hxy]
      linarith

/-- Monotone Cauchy rigidity, proved via the bounded additive extension. -/
theorem nonnegative_cauchy_linear (g : ℝ → ℝ) (hzero : g 0 = 0)
    (hmono : MonotoneOn g (Ici 0))
    (hadd : ∀ x y, 0 ≤ x → 0 ≤ y → g (x+y) = g x+g y) :
    0 ≤ g 1 ∧ ∀ x, 0 ≤ x → g x = g 1*x := by
  have hnonneg : ∀ x, 0 ≤ x → 0 ≤ g x := by
    intro x hx
    have h := hmono (show (0 : ℝ) ∈ Ici 0 from Set.mem_Ici.mpr (le_refl (0 : ℝ))) hx hx
    simpa only [hzero] using h
  let F : ℝ →+ ℝ := {
    toFun := oddExtension g
    map_zero' := by simp [oddExtension, hzero]
    map_add' := oddExtension_add g hadd }
  have hbounded : Bornology.IsBounded (F '' Icc (-1 : ℝ) 1) := by
    apply (Metric.isBounded_Icc (-g 1) (g 1)).subset
    rintro z ⟨x, hx, rfl⟩
    change -g 1 ≤ oddExtension g x ∧ oddExtension g x ≤ g 1
    by_cases h : 0 ≤ x
    · have h₀ := hnonneg x h
      have h₁ := hmono h (show (1 : ℝ) ∈ Ici 0 by norm_num) hx.2
      simp only [oddExtension, if_pos h]
      constructor <;> linarith [hnonneg 1 (by norm_num)]
    · have hn : 0 ≤ -x := by linarith
      have hn1 : -x ≤ 1 := by linarith [hx.1]
      have h₀ := hnonneg (-x) hn
      have h₁ := hmono hn (show (1 : ℝ) ∈ Ici 0 by norm_num) hn1
      simp only [oddExtension, if_neg h]
      constructor <;> linarith [hnonneg 1 (by norm_num)]
  have hcont : Continuous F :=
    F.continuous_of_isBounded_nhds_zero (Icc_mem_nhds (by norm_num) (by norm_num)) hbounded
  refine ⟨hnonneg 1 (by norm_num), ?_⟩
  intro x hx
  have h := map_real_smul F hcont x (1 : ℝ)
  simpa [F, oddExtension, hx, mul_comm] using h

/-- Zero-distance compatibility alone forces linearity; no smoothness is assumed. -/
theorem shift_rigidity (g : ℝ → ℝ) (hzero : g 0 = 0)
    (hmono : MonotoneOn g (Ici 0)) :
    ShiftCompatible g ↔ ∃ c, 0 ≤ c ∧ ∀ t, 0 ≤ t → g t = c*t := by
  constructor
  · intro hc
    have hadd : ∀ x y, 0 ≤ x → 0 ≤ y → g (x+y) = g x+g y := by
      intro x y hx hy
      have h := hc 0 x y (by norm_num) hx hy
      have h' := (spread_zero_iff _).mp h (0 : Fin 3) (1 : Fin 3)
      simp [Function.comp_def, cherry, hzero] at h'
      linarith
    have h := nonnegative_cauchy_linear g hzero hmono hadd
    exact ⟨g 1, h.1, h.2⟩
  · rintro ⟨c, _, hg⟩ s t k hs hst hk
    have ht : 0 ≤ t := hs.trans hst
    rw [map_cherry, map_cherry, hg (s+k) (add_nonneg hs hk),
      hg (t+k) (add_nonneg ht hk), hg s hs, hg t ht]
    apply (spread_zero_iff _).mpr
    intro i j
    by_cases hi : i=0 <;> by_cases hj : j=0 <;> simp [cherry, hi, hj] <;> ring

/-- Exactly the pure exponential kernels descend to projective tree space. -/
theorem kernel_rigidity (f : ℝ → ℝ) (hzero : f 0 = 1)
    (hpos : ∀ t, 0 ≤ t → 0 < f t) (hanti : AntitoneOn f (Ici 0)) :
    ShiftCompatible (logKernel f) ↔
      ∃ c, 0 ≤ c ∧ ∀ t, 0 ≤ t → f t = Real.exp (-c*t) := by
  have hg0 : logKernel f 0 = 0 := by simp [logKernel, hzero]
  have hmono : MonotoneOn (logKernel f) (Ici 0) := by
    intro s hs t ht hst
    have h := Real.log_le_log (hpos t ht) (hanti hs ht hst)
    dsimp [logKernel]
    linarith
  rw [shift_rigidity (logKernel f) hg0 hmono]
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, ?_⟩
    intro t ht
    have hlog : Real.log (f t) = -c*t := by have := h t ht; dsimp [logKernel] at this; linarith
    calc
      f t = Real.exp (Real.log (f t)) := (Real.exp_log (hpos t ht)).symm
      _ = Real.exp (-c*t) := by rw [hlog]
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, ?_⟩
    intro t ht
    simp [logKernel, h t ht]

end EvolutionaryDistortion
