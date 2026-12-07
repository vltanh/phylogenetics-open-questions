module

public import SharedSelection.Brownian

public section

open scoped BigOperators

namespace SharedSelection

private theorem environmental_sub {n r : ℕ} (V : Exposure n r)
    (variance variance' : Fin r → ℝ) (i j : Fin n) :
    environmental V (fun g => variance g - variance' g) i j =
      environmental V variance i j - environmental V variance' i j := by
  simp [environmental, sub_mul, Finset.sum_sub_distrib]

private theorem contrast_diag {n r : ℕ} (reference : Fin n) (V : Exposure n r)
    (u : Fin r → ℝ) (i : Fin n) :
    contrasts reference V u i = environmental V u i i - environmental V u reference reference := by
  unfold contrasts environmental
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro g _
  ring

theorem diagonal_contrast_recovery {n r : ℕ} (hn : 2 ≤ n)
    (T U : RootedTopology n) (b b' : Lengths n) (V : Exposure n r)
    (variance variance' : Fin r → ℝ) (reference : Fin n)
    (hk : ∀ u : Fin r → ℝ, (∀ i, contrasts reference V u i = 0) →
      ∃ c : ℝ, ∀ i j, environmental V u i j = c)
    (ha : admissible T b variance) (ha' : admissible U b' variance')
    (heq : covariance T b V variance = covariance U b' V variance') :
    sameTree T U b b' ∧ environmental V variance = environmental V variance' := by
  obtain ⟨⟨h, hc⟩, hb, _⟩ := ha
  obtain ⟨⟨h', hc'⟩, hb', _⟩ := ha'
  let u := fun g => variance g - variance' g
  have he (i j : Fin n) : environmental V u i j = brownian U b' i j - brownian T b i j := by
    have q := congrFun (congrFun heq i) j
    unfold covariance at q
    rw [environmental_sub]
    linarith
  have hz (i : Fin n) : contrasts reference V u i = 0 := by
    rw [contrast_diag, he i i, he reference reference, hc i, hc reference, hc' i, hc' reference, sub_self]
  obtain ⟨c, cval⟩ := hk u hz
  have hbc (i j : Fin n) : brownian U b' i j - brownian T b i j = c := (he i j).symm.trans (cval i j)
  obtain ⟨i, j, _, hT⟩ := root_zero hn T b
  obtain ⟨k, l, _, hU⟩ := root_zero hn U b'
  have hleft := brownian_nonnegative U b' hb' i j
  have hright := brownian_nonnegative T b hb k l
  have hc0 : c = 0 := by linarith [hbc i j, hbc k l]
  have hBeq : brownian T b = brownian U b' := by
    funext i j
    linarith [hbc i j]
  refine ⟨brownian_recovers_tree hn T U b b' ⟨h, hc⟩ ⟨h', hc'⟩ hb hb' hBeq, ?_⟩
  funext i j
  have hub := cval i j
  rw [environmental_sub] at hub
  linarith

theorem one_exposure_recovery {n : ℕ} (hn : 2 ≤ n)
    (T U : RootedTopology n) (b b' : Lengths n) (V : Exposure n 1)
    (variance variance' : Fin 1 → ℝ) (hv : ∀ i, 0 ≤ V i 0)
    (ha : admissible T b variance) (ha' : admissible U b' variance')
    (heq : covariance T b V variance = covariance U b' V variance') :
    sameTree T U b b' ∧ environmental V variance = environmental V variance' := by
  let i₀ : Fin n := ⟨0, by omega⟩
  apply diagonal_contrast_recovery hn T U b b' V variance variance' i₀ ?_ ha ha' heq
  intro u hu
  by_cases h0 : u 0 = 0
  · exact ⟨0, by simp [environmental, h0]⟩
  · have const (i : Fin n) : V i 0 = V i₀ 0 := by
      have h := hu i
      simp only [contrasts, Fin.sum_univ_one, mul_eq_zero, sub_eq_zero] at h
      have hs := h.resolve_right h0
      exact (sq_eq_sq_iff_eq_or_eq_neg.mp hs).elim id (fun he => by linarith [hv i, hv i₀])
    exact ⟨u 0 * V i₀ 0 * V i₀ 0, fun i j => by
      simp [environmental, const i, const j]⟩

end SharedSelection
