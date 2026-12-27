import SpiderPCA.Geometry
import SpiderPCA.Envelope

noncomputable section
namespace SpiderPCA
variable {α : Type*} [eqAlpha : DecidableEq α]

lemma score_nonneg (D : List (Datum α)) (hD : Valid D) (i : α) : 0 ≤ score D i := by
  apply List.sum_nonneg
  intro z hz
  rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
  split_ifs
  · exact mul_nonneg (hD x hx).2 (sq_nonneg _)
  · exact le_rfl

/-- The top-two condition is exactly dominance of every excluded ray. -/
theorem top_pair_iff (s : α → ℝ) (i j : α) (hij : i ≠ j) :
    TopPair s i j ↔ DominatesOutside s i j := by
  constructor
  · rintro ⟨_, h⟩ k hki hkj
    have h1 := h k j hkj
    have h2 := h i k (Ne.symm hki)
    constructor <;> linarith
  · intro h
    refine ⟨hij, ?_⟩
    intro k l hkl
    by_cases hki : k = i
    · subst k
      by_cases hlj : l = j
      · simp [hlj]
      · have hl := h l (Ne.symm hkl) hlj
        linarith
    · by_cases hkj : k = j
      · subst k
        by_cases hli : l = i
        · simp [hli, add_comm]
        · have hl := h l hli (Ne.symm hkl)
          linarith
      · have hk := h k hki hkj
        by_cases hli : l = i
        · simp only [hli]
          linarith
        · by_cases hlj : l = j
          · simp only [hlj]
            linarith
          · have hl := h l hli hlj
            linarith

/-- A maximizing ray pair exists for every finite spider with at least two rays. -/
theorem top_pair_exists [instFintypeα : Fintype α] (s : α → ℝ) (i j : α) (hij : i ≠ j) :
    ∃ a b, TopPair s a b := by
  let pairs : Finset (α × α) := Finset.univ.filter fun p => p.1 ≠ p.2
  have hp : pairs.Nonempty := ⟨(i,j), by simp [pairs, hij]⟩
  obtain ⟨p, hpm, hmax⟩ := Finset.exists_max_image pairs (fun p => s p.1+s p.2) hp
  refine ⟨p.1, p.2, (Finset.mem_filter.mp hpm).2, ?_⟩
  intro k l hkl
  exact hmax (k,l) (by simp [pairs, hkl])

lemma single_le_top (s : α → ℝ) (hs : ∀ k, 0 ≤ s k) (i j : α)
    (ht : TopPair s i j) (k : α) : s k ≤ s i+s j := by
  have h := (top_pair_iff s i j ht.1).mp ht
  by_cases hki : k = i
  · subst k
    linarith [hs j]
  · by_cases hkj : k = j
    · subst k
      linarith [hs i]
    · have hk := h k hki hkj
      linarith [hs j]

/-- Global comparison with every crossing and every same-ray segment. -/
theorem global_fit (D : List (Datum α)) (hD : Valid D) (i j : α)
    (ht : TopPair (score D) i j) (a b : ℝ) (hi : Capped D i a) (hj : Capped D j b) :
    crossLoss D i j a b = total D-score D i-score D j ∧
    (∀ k l c d, k ≠ l → crossLoss D i j a b ≤ crossLoss D k l c d) ∧
    (∀ k c d, 0 ≤ c → crossLoss D i j a b ≤ withinLoss D k c d) := by
  have he := capped_loss D hD i j ht.1 a b hi hj
  refine ⟨he, ?_, ?_⟩
  · intro k l c d hkl
    rw [he, score_decomposition D k l hkl]
    have hp := ht.2 k l hkl
    have h1 := penalty_nonneg D hD k c
    have h2 := penalty_nonneg D hD l d
    linarith
  · intro k c d hc
    rw [he]
    have hs := single_le_top (score D) (score_nonneg D hD) i j ht k
    have hl := within_lower_bound D hD k c d hc
    linarith

/-- Necessity as well as sufficiency: no hidden endpoint optimizer is omitted. -/
theorem crossing_optimal_iff (D : List (Datum α)) (hD : Valid D) (i j : α)
    (hij : i ≠ j) (a b : ℝ) :
    (∀ k l c d, k ≠ l → 0 ≤ c → 0 ≤ d →
      crossLoss D i j a b ≤ crossLoss D k l c d) ↔
      TopPair (score D) i j ∧ Capped D i a ∧ Capped D j b := by
  constructor
  · intro h
    let E := fun k => envelope (D.map Datum.point) k
    have hcap := h i j (E i) (E j) hij (envelope_nonneg _ i) (envelope_nonneg _ j)
    have he := capped_loss D hD i j hij (E i) (E j) (envelope_capped D i) (envelope_capped D j)
    have hd := score_decomposition D i j hij a b
    have hi := penalty_nonneg D hD i a
    have hj := penalty_nonneg D hD j b
    have hbase : crossLoss D i j a b = total D-score D i-score D j := by linarith
    have hcaps := (loss_equality_iff D hD i j hij a b).mp hbase
    refine ⟨⟨hij, ?_⟩, hcaps⟩
    intro k l hkl
    have hg := h k l (E k) (E l) hkl (envelope_nonneg _ k) (envelope_nonneg _ l)
    have hek := capped_loss D hD k l hkl (E k) (E l) (envelope_capped D k) (envelope_capped D l)
    linarith
  · rintro ⟨ht, hi, hj⟩ k l c d hkl _ _
    exact (global_fit D hD i j ht a b hi hj).2.1 k l c d hkl

/-- Every single-ray segment is strictly worse when the selected pair has two positive scores. -/
theorem no_single_ray_optimum (D : List (Datum α)) (hD : Valid D) (i j : α)
    (ht : TopPair (score D) i j) (hi : 0 < score D i) (hj : 0 < score D j)
    (a b : ℝ) (hca : Capped D i a) (hcb : Capped D j b)
    (k : α) (c d : ℝ) (hc : 0 ≤ c) :
    crossLoss D i j a b < withinLoss D k c d := by
  rw [capped_loss D hD i j ht.1 a b hca hcb]
  have hw := within_lower_bound D hD k c d hc
  have hd := (top_pair_iff (score D) i j ht.1).mp ht
  by_cases hki : k = i
  · subst k
    linarith
  · by_cases hkj : k = j
    · subst k
      linarith
    · have hk := hd k hki hkj
      linarith

/-- An exact robust certificate, with necessity over the entire moment box. -/
theorem robust_pair_iff (lo hi : α → ℝ) (hbox : ∀ k, lo k ≤ hi k)
    (i j : α) (hij : i ≠ j) :
    (∀ s, InBox s lo hi → TopPair s i j) ↔
      (∀ k, k ≠ i → k ≠ j → hi k ≤ lo i ∧ hi k ≤ lo j) := by
  constructor
  · intro h k hki hkj
    let s := Function.update lo k (hi k)
    have hs : InBox s lo hi := by
      intro z
      by_cases hz : z = k
      · subst z
        simp [s, hbox]
      · simp [s, hz, hbox]
    have hd := (top_pair_iff s i j hij).mp (h s hs)
    simpa [s, hki, hkj, Ne.symm hki, Ne.symm hkj] using hd k hki hkj
  · intro h s hs
    apply (top_pair_iff s i j hij).mpr
    intro k hki hkj
    have hk := h k hki hkj
    exact ⟨(hs k).2.trans (hk.1.trans (hs i).1),
      (hs k).2.trans (hk.2.trans (hs j).1)⟩

/-- Gap stability for a fixed top pair; the factor two is explicit. -/
theorem gap_stability (s sh : α → ℝ) (i j : α) (hij : i ≠ j) (ε : ℝ)
    (herr : ∀ k, |sh k-s k| ≤ ε)
    (hgap : ∀ k, k ≠ i → k ≠ j → s k+2*ε ≤ s i ∧ s k+2*ε ≤ s j) :
    TopPair sh i j := by
  apply (top_pair_iff sh i j hij).mpr
  intro k hki hkj
  have hk := abs_le.mp (herr k)
  have hi := abs_le.mp (herr i)
  have hj := abs_le.mp (herr j)
  have hg := hgap k hki hkj
  constructor <;> linarith

end SpiderPCA
