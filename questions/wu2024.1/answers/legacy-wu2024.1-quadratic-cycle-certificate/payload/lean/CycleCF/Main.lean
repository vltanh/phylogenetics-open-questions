import CycleCF.Reconstruction

noncomputable section
open scoped BigOperators
namespace CycleCF

/-- Exact stochastic image, including every zero-length path-edge stratum. -/
theorem realizable_iff_certificate (n : ℕ) (D : Data) :
    (∃ g z, Law n g z ∧ Matches n D g z) ↔ Certificate n D := by
  constructor
  · rintro ⟨g, z, hl, hm⟩
    exact certificate_of_matches hl hm
  · exact complete_certificate

theorem gamma_inverse {n : ℕ} {D : Data} {g : ℝ} {z : ℕ → ℝ} {p : ℕ}
    (h : Matches n D g z) (ha : Anchor n D p) : recoveredGamma n D p = g := by
  have hd : gap n D p ≠ 0 := by
    have : 0 < gap n D p := by unfold gap; linarith [ha.left_pos, ha.right_pos]
    exact ne_of_gt this
  unfold recoveredGamma
  apply (div_eq_iff hd).2
  rw [ell_of_matches h ha.upper, gap_of_matches h ha.lower ha.upper]

theorem edge_inverse {n : ℕ} {D : Data} {g : ℝ} {z : ℕ → ℝ}
    (hl : Law n g z) (h : Matches n D g z) (i : ℕ) (hin : i ≤ n + 1) :
    recoveredEdges n D g i = z i := by
  have hg : g ≠ 0 := ne_of_gt hl.1
  have hg1 : 1 - g ≠ 0 := ne_of_gt (sub_pos.mpr hl.2.1)
  by_cases hi0 : i = 0
  · subst i
    simp only [recoveredEdges, if_pos rfl]
    rw [ell_of_matches h (Nat.zero_le n)]
    field_simp [hg] <;> ring
  · by_cases hil : i = n + 1
    · subst i
      simp only [recoveredEdges, if_neg (by omega : n + 1 ≠ 0), if_pos rfl]
      rw [rho_of_matches h (by omega) (by omega)]
      field_simp [hg1] <;> ring
    · simp only [recoveredEdges, if_neg hi0, if_neg hil]
      rw [gap_of_matches h (by omega) (by omega)]
      ring

theorem anchored_parameters_unique {n : ℕ} {D : Data} {p : ℕ}
    {g₁ g₂ : ℝ} {z₁ z₂ : ℕ → ℝ} (ha : Anchor n D p)
    (hl₁ : Law n g₁ z₁) (h₁ : Matches n D g₁ z₁)
    (hl₂ : Law n g₂ z₂) (h₂ : Matches n D g₂ z₂) :
    g₁ = g₂ ∧ ∀ i, i ≤ n + 1 → z₁ i = z₂ i := by
  have hg : g₁ = g₂ := (gamma_inverse h₁ ha).symm.trans (gamma_inverse h₂ ha)
  refine ⟨hg, ?_⟩
  intro i hin
  rw [← edge_inverse hl₁ h₁ i hin, ← edge_inverse hl₂ h₂ i hin, hg]

/-- Together with `collapsed_reconstruction`, this is the exact full fiber. -/
theorem collapsed_fiber_necessary {n : ℕ} {D : Data} {g : ℝ} {z : ℕ → ℝ}
    (hl : Law n g z) (h : Matches n D g z) (hz : ZeroInterior n D) :
    ell n D 0 < g ∧ g < 1 - rho D (n + 1) ∧
      (∀ i, i ≤ n + 1 → z i = recoveredEdges n D g i) ∧
      (∀ i, 1 ≤ i → i ≤ n → z i = 1) := by
  have he := endpoint_slack hl h
  refine ⟨he.1, by linarith [he.2], ?_, ?_⟩
  · intro i hin
    exact (edge_inverse hl h i hin).symm
  · intro i hi hin
    obtain ⟨hel, her⟩ := hz i hi hin
    have hd := gap_of_matches h hi hin
    rw [gap, hel, her] at hd
    linarith

theorem pivot_independence {n : ℕ} {D : Data} {p q : ℕ}
    (hq : Quadratic n D) (hb : Bounds n D) (hp : Anchor n D p) (hqa : Anchor n D q) :
    recoveredGamma n D p = recoveredGamma n D q := by
  have hm := (anchored_reconstruction hq hb hp).2
  exact (gamma_inverse hm hqa).symm

theorem collapsed_interval_nonempty {n : ℕ} {D : Data} (hc : Collapsed n D) :
    ∃ g : ℝ, ell n D 0 < g ∧ g < 1 - rho D (n + 1) := by
  refine ⟨(ell n D 0 + (1 - rho D (n + 1))) / 2, ?_, ?_⟩ <;> linarith [hc.2]

theorem collapsed_two_distinct_parameters {n : ℕ} {D : Data}
    (hq : Quadratic n D) (hb : Bounds n D) (hc : Collapsed n D) :
    ∃ g₁ g₂ z₁ z₂, g₁ < g₂ ∧ Law n g₁ z₁ ∧ Matches n D g₁ z₁ ∧
      Law n g₂ z₂ ∧ Matches n D g₂ z₂ := by
  let a := ell n D 0
  let b := 1 - rho D (n + 1)
  have hab : a < b := by dsimp [a, b]; linarith [hc.2]
  let g₁ := (2 * a + b) / 3
  let g₂ := (a + 2 * b) / 3
  have h₁ : a < g₁ ∧ g₁ < b := by dsimp [g₁]; constructor <;> linarith
  have h₂ : a < g₂ ∧ g₂ < b := by dsimp [g₂]; constructor <;> linarith
  obtain ⟨hl₁, hm₁⟩ := collapsed_reconstruction hq hb hc.1 h₁.1 h₁.2
  obtain ⟨hl₂, hm₂⟩ := collapsed_reconstruction hq hb hc.1 h₂.1 h₂.2
  refine ⟨g₁, g₂, recoveredEdges n D g₁, recoveredEdges n D g₂, ?_, hl₁, hm₁, hl₂, hm₂⟩
  dsimp [g₁, g₂]
  linarith

theorem inequalities_are_essential :
    Quadratic 1 inadmissibleData ∧ ¬ ∃ g z, Law 1 g z ∧ Matches 1 inadmissibleData g z := by
  have hm : Matches 1 inadmissibleData (1 / 2) inadmissibleEdges := model_matches 1 _ _
  have he0 : ell 1 inadmissibleData 0 = 3 / 5 := by
    rw [ell_of_matches hm (by omega : 0 ≤ 1)]
    norm_num [inadmissibleEdges]
  have he1 : ell 1 inadmissibleData 1 = 1 / 20 := by
    rw [ell_of_matches hm (by omega : 1 ≤ 1)]
    norm_num [inadmissibleEdges]
  have hr1 : rho inadmissibleData 1 = 1 / 20 := by
    rw [rho_of_matches hm (by omega : 1 ≤ 1) (by omega : 1 ≤ 1 + 1)]
    norm_num [inadmissibleEdges]
  refine ⟨quadratic_of_matches hm, ?_⟩
  intro hf
  have hc := (realizable_iff_certificate 1 inadmissibleData).mp hf
  rcases hc.2.2 with ⟨p, hp⟩ | hz
  · have hpl := hp.lower
    have hpu := hp.upper
    have hpeq : p = 1 := by omega
    subst p
    have hh := hp.left_endpoint
    rw [gap, he1, hr1, he0] at hh
    norm_num at hh
  · have hh := (hz.1 1 (by omega) (by omega)).1
    rw [he1] at hh
    norm_num at hh

theorem inadmissible_data_positive :
    (∀ i j k, i < j → j < k → k ≤ 3 → ∀ a, 0 < inadmissibleData.hybrid i j k a) ∧
    (∀ i j k l, i < j → j < k → k < l → l ≤ 3 → ∀ a,
      0 < inadmissibleData.tree i j k l a) := by
  constructor
  · intro i j k hij hjk hk a
    have hc : (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 1 ∧ k = 3) ∨
        (i = 0 ∧ j = 2 ∧ k = 3) ∨ (i = 1 ∧ j = 2 ∧ k = 3) := by omega
    rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      fin_cases a <;>
      norm_num [inadmissibleData, modelData, hybridMap, path, inadmissibleEdges,
        Finset.prod_Ico_succ_top]
  · intro i j k l hij hjk hkl hl a
    have hi : i = 0 := by omega
    have hj : j = 1 := by omega
    have hk : k = 2 := by omega
    have hl' : l = 3 := by omega
    subst i; subst j; subst k; subst l
    fin_cases a <;>
      norm_num [inadmissibleData, modelData, treeMap, path, inadmissibleEdges,
        Finset.prod_Ico_succ_top]

end CycleCF
