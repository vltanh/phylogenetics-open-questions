import TN93Mixture.Quartet

noncomputable section
open scoped BigOperators

namespace TN93Mixture

theorem score_mixture {m : ℕ} (π : State → ℝ) (w : Fin m → ℝ)
    (P : Fin m → Law) (q : Quartet) :
    score π (mixture w P) q = ∑ k : Fin m, w k * score π (P k) q := by
  unfold score expectation mixture
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  ring

theorem marginal_mixture {m : ℕ} (w : Fin m → ℝ) (P : Fin m → Law)
    (l : Leaf) (s : State) :
    marginal (mixture w P) l s = ∑ k : Fin m, w k * marginal (P k) l s := by
  simp_rw [marginal_expectation]
  unfold expectation mixture
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  ring

theorem finite_mixture_score_exact {m : ℕ} {π : State → ℝ} (hπ : stationary π)
    (w : Fin m → ℝ) (e : Fin m → Leaf → Edge) (b : Fin m → Edge) (q t : Quartet) :
    score π (mixture w (fun k => quartetProbability π (e k) (b k) q)) t =
      if q = t then ∑ k : Fin m, w k * resolvingFactor π (e k) (b k) q else 0 := by
  rw [score_mixture]
  simp_rw [quartet_score_exact hπ]
  split_ifs <;> simp

theorem mixture_leaf_marginal {m : ℕ} {π : State → ℝ} (hπ : stationary π)
    (w : Fin m → ℝ) (hw : mixingWeights w)
    (e : Fin m → Leaf → Edge) (b : Fin m → Edge) (q : Quartet) (l : Leaf) (s : State) :
    marginal (mixture w (fun k => quartetProbability π (e k) (b k) q)) l s = π s := by
  rw [marginal_mixture]
  simp_rw [quartet_leaf_marginal hπ]
  rw [← Finset.sum_mul, hw.2]
  ring

theorem mixture_pooled_stationary {m : ℕ} {π : State → ℝ} (hπ : stationary π)
    (w : Fin m → ℝ) (hw : mixingWeights w)
    (e : Fin m → Leaf → Edge) (b : Fin m → Edge) (q : Quartet) :
    pooledStationary (mixture w (fun k => quartetProbability π (e k) (b k) q)) = π := by
  funext s
  unfold pooledStationary
  simp_rw [mixture_leaf_marginal hπ w hw]
  norm_num [Fin.sum_univ_succ] <;> ring

theorem mixture_detects_of_conditions {m : ℕ} {π : State → ℝ} (hπ : stationary π)
    (w : Fin m → ℝ) (hw : mixingWeights w)
    (e : Fin m → Leaf → Edge) (b : Fin m → Edge) (q : Quartet)
    (he : ∀ k, 0 < pendantFactor (e k) q) (hb : ∀ k, (b k).h < 1) :
    0 < score π (mixture w (fun k => quartetProbability π (e k) (b k) q)) q ∧
    ∀ t : Quartet, t ≠ q →
      score π (mixture w (fun k => quartetProbability π (e k) (b k) q)) t = 0 := by
  constructor
  · rw [finite_mixture_score_exact hπ]
    simp only [if_true]
    have hex : ∃ k : Fin m, 0 < w k := by
      by_contra h
      push_neg at h
      have hsum : ∑ k : Fin m, w k ≤ 0 := Finset.sum_nonpos (fun k hk => h k)
      linarith [hw.2]
    obtain ⟨k, hk⟩ := hex
    have hnonneg (j : Fin m) : 0 ≤ w j * resolvingFactor π (e j) (b j) q :=
      mul_nonneg (hw.1 j) (resolvingFactor_pos_of_conditions hπ (e j) (b j) q (he j) (hb j)).le
    exact lt_of_lt_of_le (mul_pos hk
      (resolvingFactor_pos_of_conditions hπ (e k) (b k) q (he k) (hb k)))
      (Finset.single_le_sum (fun j hj => hnonneg j) (Finset.mem_univ k))
  · intro t ht
    rw [finite_mixture_score_exact hπ]
    simp [Ne.symm ht]

theorem mixture_detects {m : ℕ} {π : State → ℝ} (hπ : stationary π)
    (w : Fin m → ℝ) (hw : mixingWeights w)
    (e : Fin m → Leaf → Edge) (b : Fin m → Edge)
    (he : ∀ k l, strictEdge π (e k l)) (hb : ∀ k, strictEdge π (b k)) (q : Quartet) :
    0 < score π (mixture w (fun k => quartetProbability π (e k) (b k) q)) q ∧
    ∀ t : Quartet, t ≠ q →
      score π (mixture w (fun k => quartetProbability π (e k) (b k) q)) t = 0 := by
  exact mixture_detects_of_conditions hπ w hw e b q
    (fun k => pendantFactor_pos (e k) (fun l => ⟨(he k l).2.2.1, (he k l).2.2.2⟩) q)
    (fun k => (hb k).2.1)

theorem mixture_probability_nonnegative {m : ℕ} {π : State → ℝ} (hπ : stationary π)
    (w : Fin m → ℝ) (hw : mixingWeights w)
    (e : Fin m → Leaf → Edge) (b : Fin m → Edge)
    (he : ∀ k l, admissible π (e k l)) (hb : ∀ k, admissible π (b k)) (q : Quartet)
    (p : Pattern) : 0 ≤ mixture w (fun k => quartetProbability π (e k) (b k) q) p := by
  unfold mixture
  exact Finset.sum_nonneg (fun k hk => mul_nonneg (hw.1 k)
    (quartet_probability_nonnegative hπ (e k) (b k) (he k) (hb k) q p))

theorem mixture_probability_sum_one {m : ℕ} {π : State → ℝ} (hπ : stationary π)
    (w : Fin m → ℝ) (hw : mixingWeights w)
    (e : Fin m → Leaf → Edge) (b : Fin m → Edge) (q : Quartet) :
    (∑ p : Pattern, mixture w (fun k => quartetProbability π (e k) (b k) q) p) = 1 := by
  unfold mixture
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, quartet_probability_sum_one hπ, mul_one]
  exact hw.2

theorem mixture_stationary_identifiable {m n : ℕ} {π ρ : State → ℝ}
    (hπ : stationary π) (hρ : stationary ρ)
    (w : Fin m → ℝ) (hw : mixingWeights w) (z : Fin n → ℝ) (hz : mixingWeights z)
    (e : Fin m → Leaf → Edge) (b : Fin m → Edge)
    (f : Fin n → Leaf → Edge) (c : Fin n → Edge) (q t : Quartet)
    (heq : mixture w (fun k => quartetProbability π (e k) (b k) q) =
      mixture z (fun k => quartetProbability ρ (f k) (c k) t)) : π = ρ := by
  funext s
  have hm := congrArg (fun P : Law => marginal P 0 s) heq
  simpa only [mixture_leaf_marginal hπ w hw, mixture_leaf_marginal hρ z hz] using hm

set_option maxRecDepth 2048 in
theorem mixture_topology_identifiable {m n : ℕ} {π ρ : State → ℝ}
    (hπ : stationary π) (hρ : stationary ρ)
    (w : Fin m → ℝ) (hw : mixingWeights w) (z : Fin n → ℝ) (hz : mixingWeights z)
    (e : Fin m → Leaf → Edge) (b : Fin m → Edge)
    (f : Fin n → Leaf → Edge) (c : Fin n → Edge)
    (he : ∀ k l, strictEdge π (e k l)) (hb : ∀ k, strictEdge π (b k))
    (hf : ∀ k l, strictEdge ρ (f k l)) (hc : ∀ k, strictEdge ρ (c k)) (q t : Quartet)
    (heq : mixture w (fun k => quartetProbability π (e k) (b k) q) =
      mixture z (fun k => quartetProbability ρ (f k) (c k) t)) : π = ρ ∧ q = t := by
  have hπρ := mixture_stationary_identifiable hπ hρ w hw z hz e b f c q t heq
  refine ⟨hπρ, ?_⟩
  subst ρ
  by_contra hqt
  have hpos := (mixture_detects hπ w hw e b he hb q).1
  have hzero := (mixture_detects hπ z hz f c hf hc t).2 q hqt
  rw [heq, hzero] at hpos
  exact (lt_irrefl 0) hpos

set_option maxRecDepth 2048 in
theorem mixture_topology_identifiable_of_conditions {m n : ℕ} {π ρ : State → ℝ}
    (hπ : stationary π) (hρ : stationary ρ)
    (w : Fin m → ℝ) (hw : mixingWeights w) (z : Fin n → ℝ) (hz : mixingWeights z)
    (e : Fin m → Leaf → Edge) (b : Fin m → Edge)
    (f : Fin n → Leaf → Edge) (c : Fin n → Edge) (q t : Quartet)
    (he : ∀ k, 0 < pendantFactor (e k) q) (hb : ∀ k, (b k).h < 1)
    (hf : ∀ k, 0 < pendantFactor (f k) t) (hc : ∀ k, (c k).h < 1)
    (heq : mixture w (fun k => quartetProbability π (e k) (b k) q) =
      mixture z (fun k => quartetProbability ρ (f k) (c k) t)) : π = ρ ∧ q = t := by
  have hπρ := mixture_stationary_identifiable hπ hρ w hw z hz e b f c q t heq
  refine ⟨hπρ, ?_⟩
  subst ρ
  by_contra hqt
  have hpos := (mixture_detects_of_conditions hπ w hw e b q he hb).1
  have hzero := (mixture_detects_of_conditions hπ z hz f c t hf hc).2 q hqt
  rw [heq, hzero] at hpos
  exact (lt_irrefl 0) hpos

theorem score_margin_stability (S E : Quartet → ℝ) (q : Quartet) (Δ : ℝ)
    (hΔ : 0 < Δ) (hq : S q = Δ) (hzero : ∀ t, t ≠ q → S t = 0)
    (herr : ∀ t, |E t - S t| < Δ / 2) :
    ∀ t, t ≠ q → E t < E q := by
  intro t ht
  have hg := (abs_lt.mp (herr q)).1
  have hb := (abs_lt.mp (herr t)).2
  rw [hq] at hg
  rw [hzero t ht] at hb
  linarith

end TN93Mixture
