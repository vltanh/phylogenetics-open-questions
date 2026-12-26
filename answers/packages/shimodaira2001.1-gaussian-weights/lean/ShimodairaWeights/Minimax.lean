module

public import ShimodairaWeights.Normal

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology BigOperators

namespace ShimodairaWeights

private theorem tieProduct_mono {d : ℕ} {x y : Scores d} (hxy : ∀ i, x i ≤ y i) :
    tieProduct x ≤ tieProduct y :=
  Finset.prod_le_prod₀ (fun i _ => (normalCDF_positive (x i)).le)
    (fun i _ => normalCDF_strictMono.monotone (hxy i))

private theorem tieProduct_lt {d : ℕ} {x y : Scores d} (hxy : ∀ i, x i ≤ y i)
    (hStrict : ∃ i, x i < y i) : tieProduct x < tieProduct y :=
  Finset.prod_lt_prod₀ (fun i _ => normalCDF_positive (x i))
    (fun i _ => normalCDF_strictMono.monotone (hxy i))
    (hStrict.imp fun _i hi => ⟨Finset.mem_univ _, normalCDF_strictMono hi⟩)

private theorem scalar_coverage {d : ℕ} (hd : 0 < d) (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) :
    ∃ k, (normalCDF k) ^ d = p := by
  have hCont := normalCDF_continuous.pow d
  have hLo : Tendsto (fun t => (normalCDF t) ^ d) atBot (𝓝 0) := by
    simpa [hd.ne'] using normal_atBot.pow d
  have hHi : Tendsto (fun t => (normalCDF t) ^ d) atTop (𝓝 1) := by
    simpa using normal_atTop.pow d
  obtain ⟨k, _, hk⟩ :=
    isPreconnected_univ.intermediate_value_Ioo (by simp) (by simp)
      hCont.continuousOn hLo hHi hp
  exact ⟨k, hk⟩

private noncomputable def ratioOrderIso (h : ℝ) (hh : 0 < h) : ℝ ≃o Ioo (0 : ℝ) 1 :=
  let props := gaussian_ratio_increases h hh
  StrictMono.orderIsoOfSurjective
    (fun t => ⟨ratio h t, props.2.2 ▸ ⟨t, rfl⟩⟩)
    props.1
    (fun eta => by
      have hm : eta.val ∈ range (ratio h) := props.2.2.symm ▸ eta.prop
      obtain ⟨t, ht⟩ := hm
      exact ⟨t, Subtype.ext ht⟩)

private theorem equalized_exists {d : ℕ} (hd : 0 < d) (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1)
    (h : Scores d) (hh : ∀ i, 0 < h i) : ∃ t, Equalized p h t := by
  classical
  let i0 : Fin d := ⟨0, hd⟩
  let : Nonempty (Fin d) := ⟨i0⟩
  let : PreconnectedSpace (Ioo (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ioo
  let f (i : Fin d) := ratioOrderIso (h i) (hh i)
  let inverseRow (eta : Ioo (0 : ℝ) 1) : Scores d := fun i => (f i).symm eta
  let attained (eta : Ioo (0 : ℝ) 1) := tieProduct (inverseRow eta)
  have hc (i : Fin d) : Continuous (fun eta => normalCDF ((f i).symm eta)) :=
    normalCDF_continuous.comp (f i).symm.continuous
  have hCont : Continuous attained := by
    unfold attained tieProduct inverseRow
    fun_prop
  obtain ⟨k, hk⟩ := scalar_coverage hd p hp
  have hT : tieProduct (fun _ : Fin d => k) = p := by
    simpa [tieProduct] using hk
  obtain ⟨iL, _, hiL⟩ :=
    Finset.exists_min_image Finset.univ (fun i => f i (k - 1)) Finset.univ_nonempty
  obtain ⟨iR, _, hiR⟩ :=
    Finset.exists_max_image Finset.univ (fun i => f i (k + 1)) Finset.univ_nonempty
  let thresholdL := f iL (k - 1)
  let thresholdR := f iR (k + 1)
  have hL (i : Fin d) : inverseRow thresholdL i ≤ k - 1 := by
    have h := (f i).symm.monotone (hiL i (Finset.mem_univ i))
    simpa [inverseRow, thresholdL, f] using h
  have hR (i : Fin d) : k + 1 ≤ inverseRow thresholdR i := by
    have h := (f i).symm.monotone (hiR i (Finset.mem_univ i))
    simpa [inverseRow, thresholdR, f] using h
  have hBelow : attained thresholdL ≤ p := by
    rw [← hT]
    exact tieProduct_mono (fun i => (hL i).trans (by linarith))
  have hAbove : p ≤ attained thresholdR := by
    rw [← hT]
    exact tieProduct_mono (fun i => (show k ≤ k + 1 by linarith).trans (hR i))
  obtain ⟨eta, _, hEta⟩ := isPreconnected_univ.intermediate_value (mem_univ thresholdL)
    (mem_univ thresholdR) hCont.continuousOn ⟨hBelow, hAbove⟩
  refine ⟨inverseRow eta, hEta, eta, eta.prop, ?_⟩
  intro i
  exact congrArg Subtype.val ((f i).apply_symm_apply eta)

private theorem equalized_optimal {d : ℕ} (hd : 0 < d) (p : ℝ) (hp : 0 < p)
    (h : Scores d) (hh : ∀ i, 0 < h i) (t : Scores d) (ht : Equalized p h t) :
    ∀ y, OnTarget p y →
      worstChallenger h t ≤ worstChallenger h y ∧
        (worstChallenger h t = worstChallenger h y ↔ y = t) := by
  obtain ⟨htp, eta, heta, hRatios⟩ := ht
  let i0 : Fin d := ⟨0, hd⟩
  have htWorst : worstChallenger h t = p * eta := by
    have hSingle (i : Fin d) : oneChallenger h t i = p * eta := by
      rw [oneChallenger, htp, hRatios i]
    have hRange : range (oneChallenger h t) = {p * eta} := by
      ext r
      constructor
      · rintro ⟨i,rfl⟩
        exact hSingle i
      · intro hr
        exact ⟨i0, (hSingle i0).trans hr.symm⟩
    rw [worstChallenger, hRange, csSup_singleton]
  intro y hy
  by_cases heq : y = t
  · subst y
    simp
  have hAbove : ∃ i, t i < y i := by
    by_contra hNo
    push Not at hNo
    have hStrict : ∃ i, y i < t i := by
      by_contra hNoStrict
      push Not at hNoStrict
      exact heq (funext (fun i => le_antisymm (hNo i) (hNoStrict i)))
    have hlt := tieProduct_lt hNo hStrict
    exact (not_lt_of_ge hy) (htp ▸ hlt)
  obtain ⟨i, hi⟩ := hAbove
  have hPoint : oneChallenger h y i ≤ worstChallenger h y :=
    le_csSup (Set.finite_range _).bddAbove ⟨i,rfl⟩
  have hRatio : eta < ratio (h i) (y i) := by
    rw [← hRatios i]
    exact (gaussian_ratio_increases (h i) (hh i)).1 hi
  have hValue : p * eta < oneChallenger h y i := by
    unfold oneChallenger
    exact (mul_lt_mul_of_pos_left hRatio hp).trans_le
      (mul_le_mul_of_nonneg_right hy (heta.1.trans hRatio).le)
  have hStrict := (htWorst ▸ hValue).trans_le hPoint
  exact ⟨hStrict.le, ⟨fun eq => False.elim ((ne_of_lt hStrict) eq), fun eq => False.elim (heq eq)⟩⟩

theorem equalized_minimax {d : ℕ} (hd : 0 < d) (p : ℝ)
    (hp : p ∈ Set.Ioo (1 / 2 : ℝ) 1) (h : Scores d) (hh : ∀ i, 0 < h i) :
    ∃ t, Equalized p h t ∧ ∀ y, OnTarget p y →
      worstChallenger h t ≤ worstChallenger h y ∧
        (worstChallenger h t = worstChallenger h y ↔ y = t) := by
  have hp0 : 0 < p := (show (0:ℝ) < 1 / 2 by norm_num).trans hp.1
  obtain ⟨t, ht⟩ := equalized_exists hd p ⟨hp0, hp.2⟩ h hh
  exact ⟨t, ht, equalized_optimal hd p hp0 h hh t ht⟩

theorem equal_standardized_shifts {d : ℕ} (hd : 0 < d) (p h : ℝ)
    (hp : p ∈ Set.Ioo (1 / 2 : ℝ) 1) (hh : 0 < h) :
    ∃ k, (normalCDF k) ^ d = p ∧
      ∀ t : Scores d, OnTarget p t →
        worstChallenger (fun _ : Fin d => h) (fun _ => k) ≤ worstChallenger (fun _ => h) t ∧
          (worstChallenger (fun _ : Fin d => h) (fun _ => k) =
            worstChallenger (fun _ => h) t ↔ t = fun _ => k) := by
  have hp0 : 0 < p := (show (0:ℝ) < 1 / 2 by norm_num).trans hp.1
  obtain ⟨k, hk⟩ := scalar_coverage hd p ⟨hp0, hp.2⟩
  have hEta : ratio h k ∈ Ioo (0 : ℝ) 1 :=
    (gaussian_ratio_increases h hh).2.2 ▸ ⟨k,rfl⟩
  have ht : Equalized p (fun _ : Fin d => h) (fun _ => k) :=
    ⟨by simpa [tieProduct] using hk, ratio h k, hEta, fun _ => rfl⟩
  exact ⟨k, hk, equalized_optimal hd p hp0 _ (fun _ => hh) _ ht⟩

end ShimodairaWeights
