module

public import BlockInformation.Main

public section

namespace BlockInformationChallenge

open BlockInformation Filter

theorem exact_site_information : siteInformation = 57 / 52 := by
  exact BlockInformationProof.exact_site_information

theorem contrast_row_sum (i : Fin 4) : (∑ j : Fin 4, splitContrast i j) = 0 := by
  exact BlockInformationProof.contrast_row_sum i

theorem exact_gaussian_information : gaussianInformation = 4 / 3 := by
  exact BlockInformationProof.exact_gaussian_information

theorem exact_crossover : siteInformation / gaussianInformation = 171 / 208 := by
  exact BlockInformationProof.exact_crossover

theorem exact_score_means (b : ℕ) (hb : 0 < b) (q : ℚ) (_hq : 0 ≤ q ∧ q ≤ 1) :
    blockMean b (plusPattern q) = (2 / 3) * (1 - q) ∧
      blockMean b (minusPattern q) = -(2 / 3) * (1 - q) := by
  exact BlockInformationProof.exact_score_means b hb q _hq

theorem exact_star_score_variance (b : ℕ) (hb : 0 < b) :
    blockSecondMoment b (plusPattern 1) = blockVariance b := by
  exact BlockInformationProof.exact_star_score_variance b hb

theorem score_efficiency (b : ℕ) (hb : 0 < b) :
    gaussianInformation ^ 2 / blockVariance b = (4 / 3) / (1 + 2 / (9 * b : ℚ)) := by
  exact BlockInformationProof.score_efficiency b hb

theorem crossover_accuracy (c κ : ℝ) (hc : 0 < c) (_hκ : 0 ≤ κ)
    (hPhi : StrictMono Phi) :
    (Phi (c * Real.sqrt (57 / 52) / 2) <
      Phi (c * Real.sqrt (4 * κ / 3) / 2)) ↔ 171 / 208 < κ := by
  exact BlockInformationProof.crossover_accuracy c κ hc _hκ hPhi

theorem long_block_approximation (B b : ℕ → ℕ) (error : ℕ → ℝ)
    (C : ℝ) (_hC : 0 ≤ C)
    (herr : ∀ n, 0 ≤ error n ∧ error n ≤
      C * (B n : ℝ) * (Real.log (b n : ℝ)) ^ 6 / Real.sqrt (b n : ℝ))
    (hbudget : Tendsto (fun n =>
      (B n : ℝ) * (Real.log (b n : ℝ)) ^ 6 / Real.sqrt (b n : ℝ)) atTop (nhds 0)) :
    Tendsto error atTop (nhds 0) := by
  exact BlockInformationProof.long_block_approximation B b error C _hC herr hbudget

theorem finite_marker_beats_global (aligned global : ℕ → ℝ) (g : ℝ)
    (hgap : g < 1) (ha : Tendsto aligned atTop (nhds 1))
    (hg : Tendsto global atTop (nhds g)) :
    ∃ m, ∀ᶠ n in atTop, global n < aligned m := by
  exact BlockInformationProof.finite_marker_beats_global aligned global g hgap ha hg

theorem phi_strict : StrictMono Phi := by
  exact BlockInformationProof.phi_strict

theorem compare_limits (c κ : ℝ) (hc : 0 < c) (hκ : 0 ≤ κ) :
    (Phi (c * Real.sqrt (57 / 52) / 2) <
      Phi (c * Real.sqrt (4 * κ / 3) / 2)) ↔ 171 / 208 < κ := by
  exact BlockInformationProof.compare_limits c κ hc hκ

theorem product_regret {α : Type} [Fintype α] (p q s : α → ℝ)
    (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1)
    (h : ∀ i, 0 < p i) (k : ∀ i, 0 < q i)
    (swap : α ≃ α) (pq : ∀ i, p (swap i) = q i) (qp : ∀ i, q (swap i) = p i)
    (flip : ∀ i, s (swap i) = -s i) (n : ℕ) :
    let L := av (p+q) (fun i => llr p q i ^ 2)
    let D := av (p+q) (fun i => (llr p q i - s i)^2)
    4 * regret (law p n) (law q n) (tot s) ^ 2 ≤ (2 + n * L) * (n * D) := by
  exact BlockInformationProof.product_regret p q s hp hq h k swap pq qp flip n

theorem vanishing_regret (A : ℕ → Type) [∀ m, Fintype (A m)]
    (p q s : ∀ m, A m → ℝ) (B : ℕ → ℕ) (C : ℝ)
    (hp : ∀ m, ∑ i, p m i = 1) (hq : ∀ m, ∑ i, q m i = 1)
    (h : ∀ m i, 0 < p m i) (k : ∀ m i, 0 < q m i)
    (swap : ∀ m, A m ≃ A m)
    (pq : ∀ m i, p m (swap m i) = q m i) (qp : ∀ m i, q m (swap m i) = p m i)
    (flip : ∀ m i, s m (swap m i) = -s m i)
    (bounded : ∀ᶠ m in atTop, B m * av (p m + q m) (fun i => llr (p m) (q m) i ^ 2) ≤ C)
    (small : Tendsto (fun m => B m * av (p m + q m)
      (fun i => (llr (p m) (q m) i - s m i)^2)) atTop (nhds 0)) :
    Tendsto (fun m => regret (law (p m) (B m)) (law (q m) (B m)) (tot (s m)))
      atTop (nhds 0) := by
  exact BlockInformationProof.vanishing_regret A p q s B C hp hq h k swap pq qp flip bounded small

end BlockInformationChallenge
