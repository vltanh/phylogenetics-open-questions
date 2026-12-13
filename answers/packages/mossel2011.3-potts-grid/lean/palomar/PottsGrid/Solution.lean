import PottsGrid.Defs

open scoped BigOperators
open PottsGrid

noncomputable section

namespace PottsGridChallenge

theorem potts_composition {q : ℕ} (hq : 2 ≤ q) (a c : ℝ) (i j : Fin q) :
    (∑ x : Fin q, channel q a i x * channel q c x j) = channel q (a*c) i j := by
  sorry

theorem common_degradation {n q : ℕ} (hq : 2 ≤ q) (T : IndexedTree n)
    (fidelity : Fin n → ℝ) (theta : ℝ) (htheta : 0 < theta)
    (hF : ∀ v, theta ≤ fidelity v ∧ fidelity v ≤ 1) :
    ∃ G : ((v : T.leaves) → Fin q) → ((v : T.leaves) → Fin q) → ℝ,
      stochastic G ∧ ∀ rootState y,
        treeLeafLaw T (fun _ => theta) rootState y =
          ∑ z, treeLeafLaw T fidelity rootState z * G z y := by
  sorry

theorem observable_calibration {q : ℕ} (hq : 2 ≤ q) {Y : Type} [Fintype Y]
    (K : Fin q → Y → ℝ) (hK : stochastic K)
    (relabel : Equiv.Perm (Fin q) → Equiv.Perm Y)
    (heq : ∀ σ i y, K (σ i) (relabel σ y) = K i y) :
    (∀ i j, (∑ y, K i y * tieVector K y j) = channel q (calibratedFidelity K) i j) ∧
    ((∑ y, ((∑ i, K i y) / (q : ℝ)) * maxPosterior K y) =
      (∑ y, maxLikelihood K y) / (q : ℝ)) := by
  sorry

theorem calibrated_pair_agreement {q : ℕ} (hq : 2 ≤ q) {A B : Type}
    [Fintype A] [Fintype B]
    (KU : Fin q → A → ℝ) (KV : Fin q → B → ℝ)
    (d a c : ℝ)
    (hu : ∀ i x, (∑ y, KU i y * tieVector KU y x) = channel q a i x)
    (hv : ∀ i x, (∑ y, KV i y * tieVector KV y x) = channel q c i x) :
    ((1 / (q : ℝ)) *
      ∑ i : Fin q, ∑ j : Fin q, channel q d i j *
        ∑ y : A, ∑ z : B, KU i y * KV j z *
          ∑ x : Fin q, tieVector KU y x * tieVector KV z x) =
      matchMean q d a c := by
  sorry

theorem calibration_ratio_error (a c x y d est a₀ ε : ℝ)
    (hpos : 0 < a₀) (hε : 0 ≤ ε ∧ ε ≤ a₀/4)
    (ha : a₀ ≤ a ∧ a ≤ 1) (hc : a₀ ≤ c ∧ c ≤ 1)
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (hd : 0 ≤ d ∧ d ≤ 1)
    (h1 : |a-x| ≤ ε) (h2 : |c-y| ≤ ε) (h3 : |est-a*c*d| ≤ ε) :
    |est/(x*y)-d| ≤ 12*ε/(a₀^2) := by
  sorry

theorem exact_grid_censor (r est : ℝ) (L m : ℕ)
    (hr : 0 < r ∧ r < 1) (hL : 1 ≤ L)
    (hest : |est-r^m| ≤ (r^(6*L)-r^(6*L+1))/8) :
    (roundThreshold r L < est ↔ m ≤ 6*L) ∧
    (m ≤ 6*L → ∀ j ≤ 6*L, j ≠ m → |est-r^m| < |est-r^j|) := by
  sorry

theorem sibling_quartet_filter {V P : Type} (d : V → V → ℕ) (L : ℕ)
    (parent : V → P)
    (hshort : ∀ u v, u ≠ v → parent u = parent v → d u v ≤ 2*L)
    (hkeep : ∀ u v w z, distinctQuartet u v w z → parent u = parent v →
      ¬ separatedQuartet d u v w z)
    (hwitness : ∀ u v, u ≠ v → parent u ≠ parent v → d u v ≤ 2*L →
      ∃ w z, distinctQuartet u v w z ∧ shortQuartet d L u v w z ∧
        separatedQuartet d u v w z)
    (u v : V) (hne : u ≠ v) :
    (d u v ≤ 2*L ∧ (∀ w z, distinctQuartet u v w z →
      shortQuartet d L u v w z → ¬ separatedQuartet d u v w z)) ↔
      parent u = parent v := by
  sorry

theorem logarithmic_complete_grid_recovery (b q L : ℕ)
    (hb : 2 ≤ b) (hq : 2 ≤ q) (hL : 1 ≤ L) (r : ℝ) (hr : 0 < r ∧ r < 1)
    (hASR : ∃ a : ℝ, 0 < a ∧ ∀ h, 1/(q : ℝ) + a ≤
      homogeneousSuccess b h q (r^L)) :
    ∃ A : (h k : ℕ) → (Fin k → Pattern b h q) → Leaf b h → Leaf b h → ℕ,
    ∃ C : ℝ, 0 < C ∧ ∀ (h k : ℕ) (δ : ℝ), 1 ≤ h → 0 < δ → δ < 1 →
      C * (Real.log ((b : ℝ)^h) + Real.log (1/δ)) ≤ (k : ℝ) →
      ∀ (edges : Address b h → Fin L) (labels : Equiv.Perm (Leaf b h)),
        1 - δ ≤ ∑ Y : Fin k → Pattern b h q,
          if A h k Y = leafGridDistance edges labels then
            ∏ s, gridPatternLaw r edges labels (Y s) else 0 := by
  sorry

end PottsGridChallenge
