import CycleCF.Necessity

noncomputable section
open scoped BigOperators
namespace CycleCF

theorem left_extension {n : ℕ} {D : Data} {g : ℝ} {z : ℕ → ℝ}
    (hq : Quadratic n D)
    (he : ∀ i, i ≤ n → ell n D i = g * (1 - z i))
    (hd : ∀ i, 1 ≤ i → i ≤ n → gap n D i = 1 - z i)
    (i j : ℕ) (hij : i < j) (hj : j ≤ n + 1) :
    left n D i j = g * (1 - path z i j) := by
  have claim : ∀ j i, i < j → j ≤ n + 1 →
      left n D i j = g * (1 - path z i j) := by
    intro j
    induction j with
    | zero => intro i hi; omega
    | succ j ih =>
        intro i hi hj
        by_cases heq : i = j
        · subst i
          simpa [ell, path_adjacent] using he j (by omega)
        · have hij : i < j := by omega
          rw [hq.left_step i j hij (by omega), ih i hij (by omega),
            he j (by omega), hd j (by omega) (by omega), path_step_right z hij.le]
          ring
  exact claim j i hij hj

theorem right_extension {n : ℕ} {D : Data} {g : ℝ} {z : ℕ → ℝ}
    (hq : Quadratic n D)
    (he : ∀ i, 1 ≤ i → i ≤ n + 1 → rho D i = (1 - g) * (1 - z i))
    (hd : ∀ i, 1 ≤ i → i ≤ n → gap n D i = 1 - z i)
    (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n + 2) :
    right D i j = (1 - g) * (1 - path z i j) := by
  have claim : ∀ d i j, j - i = d → 1 ≤ i → i < j → j ≤ n + 2 →
      right D i j = (1 - g) * (1 - path z i j) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
        intro i j hdif hi hij hj
        by_cases heq : j = i + 1
        · subst j
          simpa [rho, path_adjacent] using he i hi (by omega)
        · have hs : i + 1 < j := by omega
          have hh := ih (j - (i + 1)) (by omega) (i + 1) j rfl (by omega) hs hj
          rw [hq.right_step i j hi hs hj, hh, he i hi (by omega),
            hd i hi (by omega), path_step_left z hij]
          ring
  exact claim (j - i) i j rfl hi hij hj

theorem matches_of_edge_factors {n : ℕ} {D : Data} {g : ℝ} {z : ℕ → ℝ}
    (hq : Quadratic n D)
    (he : ∀ i, i ≤ n → ell n D i = g * (1 - z i))
    (hr : ∀ i, 1 ≤ i → i ≤ n + 1 → rho D i = (1 - g) * (1 - z i))
    (hd : ∀ i, 1 ≤ i → i ≤ n → gap n D i = 1 - z i) :
    Matches n D g z := by
  constructor
  · intro i j k hij hjk hk
    apply triple_ext
    · rw [hq.hybrid_sum i j k hij hjk hk, hybrid_sum]
    · rw [hq.hybrid_left i j k hij hjk hk, hybrid_left]
      exact left_extension hq he hd i j hij (by omega)
    · rw [hq.hybrid_right i j k hij hjk hk, hybrid_right]
      exact right_extension hq hr hd j k (by omega) hjk hk
  · intro i j k l hij hjk hkl hl
    have hs := hq.tree_sum i j k l hij hjk hkl hl
    have heq := hq.tree_equal i j k l hij hjk hkl hl
    have hg := hq.tree_gap i j k l hij hjk hkl hl
    rw [left_extension hq he hd j k hjk (by omega),
      right_extension hq hr hd j k (by omega) hjk (by omega)] at hg
    have hm : D.tree i j k l 1 = path z j k / 3 := by nlinarith [hg]
    funext a
    fin_cases a <;> dsimp [treeMap] <;> linarith

theorem anchor_gamma_domain {n : ℕ} {D : Data} {p : ℕ} (ha : Anchor n D p) :
    0 < recoveredGamma n D p ∧ recoveredGamma n D p < 1 ∧
      ell n D 0 < recoveredGamma n D p ∧
      rho D (n + 1) < 1 - recoveredGamma n D p := by
  have hd : 0 < gap n D p := by unfold gap; linarith [ha.left_pos, ha.right_pos]
  have hdn := ne_of_gt hd
  have hcomp : 1 - recoveredGamma n D p = rho D p / gap n D p := by
    unfold recoveredGamma
    field_simp [hdn]
    unfold gap
    ring
  refine ⟨div_pos ha.left_pos hd, ?_, ?_, ?_⟩
  · unfold recoveredGamma
    apply (div_lt_one hd).2
    unfold gap
    linarith [ha.right_pos]
  · unfold recoveredGamma
    apply (lt_div_iff₀ hd).2
    simpa [mul_comm] using ha.left_endpoint
  · rw [hcomp]
    apply (lt_div_iff₀ hd).2
    simpa [mul_comm] using ha.right_endpoint

theorem anchor_balance {n : ℕ} {D : Data} {p : ℕ}
    (hq : Quadratic n D) (ha : Anchor n D p) (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
    ell n D i = recoveredGamma n D p * gap n D i ∧
      rho D i = (1 - recoveredGamma n D p) * gap n D i := by
  have hd : gap n D p ≠ 0 := by
    have : 0 < gap n D p := by unfold gap; linarith [ha.left_pos, ha.right_pos]
    exact ne_of_gt this
  have hm := hq.ratio i p hi hin ha.lower ha.upper
  have hl : ell n D i = recoveredGamma n D p * gap n D i := by
    unfold recoveredGamma
    field_simp [hd]
    unfold gap
    nlinarith [hm]
  refine ⟨hl, ?_⟩
  unfold gap at hl ⊢
  nlinarith

theorem recovered_law {n : ℕ} {D : Data} {g : ℝ}
    (hb : Bounds n D) (hg : 0 < g) (hg1 : g < 1)
    (ha : ell n D 0 < g) (hc : rho D (n + 1) < 1 - g) :
    Law n g (recoveredEdges n D g) := by
  refine ⟨hg, hg1, ?_⟩
  intro i hin
  by_cases hi0 : i = 0
  · subst i
    simp only [recoveredEdges, if_pos rfl, ↓reduceIte]
    have hlt := (div_lt_one hg).2 ha
    have hnon := div_nonneg hb.left_endpoint hg.le
    constructor <;> linarith
  · by_cases hil : i = n + 1
    · subst i
      simp only [recoveredEdges, if_neg (by omega : n + 1 ≠ 0), if_pos rfl, ↓reduceIte]
      have hp : 0 < 1 - g := by linarith
      have hlt := (div_lt_one hp).2 hc
      have hnon := div_nonneg hb.right_endpoint hp.le
      constructor <;> linarith
    · simp only [recoveredEdges, if_neg hi0, if_neg hil]
      have hb' := hb.internal i (by omega) (by omega)
      unfold gap at *
      constructor <;> linarith

theorem recovered_matches {n : ℕ} {D : Data} {g : ℝ}
    (hq : Quadratic n D) (hg : g ≠ 0) (hg1 : 1 - g ≠ 0)
    (hbal : ∀ i, 1 ≤ i → i ≤ n →
      ell n D i = g * gap n D i ∧ rho D i = (1 - g) * gap n D i) :
    Matches n D g (recoveredEdges n D g) := by
  have he : ∀ i, i ≤ n → ell n D i = g * (1 - recoveredEdges n D g i) := by
    intro i hin
    by_cases hi0 : i = 0
    · subst i
      simp only [recoveredEdges, if_pos rfl, ↓reduceIte]
      field_simp [hg] <;> ring
    · simp only [recoveredEdges, if_neg hi0, if_neg (by omega : i ≠ n + 1)]
      have hh := (hbal i (by omega) hin).1
      nlinarith
  have hr : ∀ i, 1 ≤ i → i ≤ n + 1 →
      rho D i = (1 - g) * (1 - recoveredEdges n D g i) := by
    intro i hi hin
    by_cases hil : i = n + 1
    · subst i
      simp only [recoveredEdges, if_neg (by omega : n + 1 ≠ 0), if_pos rfl, ↓reduceIte]
      field_simp [hg1] <;> ring
    · simp only [recoveredEdges, if_neg (by omega : i ≠ 0), if_neg hil]
      have hh := (hbal i hi (by omega)).2
      nlinarith
  have hd : ∀ i, 1 ≤ i → i ≤ n → gap n D i = 1 - recoveredEdges n D g i := by
    intro i hi hin
    rw [gap, he i hin, hr i hi (by omega)]
    ring
  exact matches_of_edge_factors hq he hr hd

theorem anchored_reconstruction {n : ℕ} {D : Data} {p : ℕ}
    (hq : Quadratic n D) (hb : Bounds n D) (ha : Anchor n D p) :
    Law n (recoveredGamma n D p) (recoveredEdges n D (recoveredGamma n D p)) ∧
      Matches n D (recoveredGamma n D p) (recoveredEdges n D (recoveredGamma n D p)) := by
  obtain ⟨hg, hg1, he, hr⟩ := anchor_gamma_domain ha
  exact ⟨recovered_law hb hg hg1 he hr,
    recovered_matches hq (ne_of_gt hg) (ne_of_gt (sub_pos.mpr hg1)) (anchor_balance hq ha)⟩

theorem collapsed_reconstruction {n : ℕ} {D : Data} {g : ℝ}
    (hq : Quadratic n D) (hb : Bounds n D) (hz : ZeroInterior n D)
    (hlo : ell n D 0 < g) (hhi : g < 1 - rho D (n + 1)) :
    Law n g (recoveredEdges n D g) ∧ Matches n D g (recoveredEdges n D g) := by
  have hg : 0 < g := lt_of_le_of_lt hb.left_endpoint hlo
  have hg1 : g < 1 := by linarith [hb.right_endpoint]
  have hr : rho D (n + 1) < 1 - g := by linarith
  refine ⟨recovered_law hb hg hg1 hlo hr,
    recovered_matches hq (ne_of_gt hg) (ne_of_gt (sub_pos.mpr hg1)) ?_⟩
  intro i hi hin
  obtain ⟨he, hr⟩ := hz i hi hin
  simp [gap, he, hr]

theorem complete_certificate {n : ℕ} {D : Data} (h : Certificate n D) :
    ∃ g z, Law n g z ∧ Matches n D g z := by
  obtain ⟨hq, hb, ha | hc⟩ := h
  · obtain ⟨p, hp⟩ := ha
    exact ⟨recoveredGamma n D p, recoveredEdges n D (recoveredGamma n D p),
      anchored_reconstruction hq hb hp⟩
  · let g : ℝ := (ell n D 0 + (1 - rho D (n + 1))) / 2
    have hlo : ell n D 0 < g := by dsimp [g]; linarith [hc.2]
    have hhi : g < 1 - rho D (n + 1) := by dsimp [g]; linarith [hc.2]
    exact ⟨g, recoveredEdges n D g, collapsed_reconstruction hq hb hc.1 hlo hhi⟩

end CycleCF
