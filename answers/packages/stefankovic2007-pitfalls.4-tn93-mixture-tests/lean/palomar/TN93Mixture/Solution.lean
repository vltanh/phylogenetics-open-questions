import TN93Mixture.Main

noncomputable section
open scoped BigOperators
open Filter Topology
open TN93Mixture

namespace TN93MixtureChallenge

theorem kernel_row_sum {π : State → ℝ} (hπ : stationary π) (e : Edge) (i : State) :
    ∑ j : State, kernel π e i j = 1 := by
  exact TN93Mixture.kernel_row_sum hπ e i

theorem kernel_nonnegative {π : State → ℝ} (hπ : stationary π) {e : Edge}
    (he : admissible π e) (i j : State) : 0 ≤ kernel π e i j := by
  exact TN93Mixture.kernel_nonnegative hπ he i j

theorem detailed_balance {π : State → ℝ} (e : Edge) (i j : State) :
    π i * kernel π e i j = π j * kernel π e j i := by
  exact TN93Mixture.detailed_balance e i j

theorem stationary_kernel {π : State → ℝ} (hπ : stationary π) (e : Edge) (j : State) :
    ∑ i : State, π i * kernel π e i j = π j := by
  exact TN93Mixture.stationary_kernel hπ e j

theorem tn93_edge_admissible {π : State → ℝ} (hπ : stationary π)
    (αR αY β t : ℝ) (hαR : 0 ≤ αR) (hαY : 0 ≤ αY) (hβ : 0 ≤ β) (ht : 0 ≤ t) :
    admissible π (tn93Edge π αR αY β t) := by
  exact TN93Mixture.tn93_edge_admissible hπ αR αY β t hαR hαY hβ ht

theorem tn93_edge_strict {π : State → ℝ} (hπ : stationary π)
    (αR αY β t : ℝ) (hαR : 0 ≤ αR) (hαY : 0 ≤ αY) (hβ : 0 < β) (ht : 0 < t) :
    strictEdge π (tn93Edge π αR αY β t) := by
  exact TN93Mixture.tn93_edge_strict hπ αR αY β t hαR hαY hβ ht

theorem eigen_u {π : State → ℝ} (hπ : stationary π) (e : Edge) (i : State) :
    act π e (u π) i = e.r * u π i := by
  exact TN93Mixture.eigen_u hπ e i

theorem eigen_v {π : State → ℝ} (hπ : stationary π) (e : Edge) (i : State) :
    act π e (v π) i = e.y * v π i := by
  exact TN93Mixture.eigen_v hπ e i

theorem disjoint_uv (π : State → ℝ) (i : State) : u π i * v π i = 0 := by
  exact TN93Mixture.disjoint_uv π i

theorem internal_moment {π : State → ℝ} (hπ : stationary π) (b : Edge) :
    (∑ i : State, ∑ j : State, π i * kernel π b i j * (u π i) ^ 2 * (v π j) ^ 2) =
      (1 - b.h) * normU π * normV π := by
  exact TN93Mixture.internal_moment hπ b

theorem expectation_factor (π : State → ℝ) (e : Leaf → Edge) (b : Edge)
    (q : Quartet) (w : Leaf → State → ℝ) :
    expectation (quartetProbability π e b q) w =
      ∑ i : State, ∑ j : State, π i * kernel π b i j *
        (act π (e 0) (w 0) (parent q i j 0) *
         act π (e 1) (w 1) (parent q i j 1) *
         act π (e 2) (w 2) (parent q i j 2) *
         act π (e 3) (w 3) (parent q i j 3)) := by
  exact TN93Mixture.expectation_factor π e b q w

theorem quartet_score_exact {π : State → ℝ} (hπ : stationary π)
    (e : Leaf → Edge) (b : Edge) (q t : Quartet) :
    score π (quartetProbability π e b q) t =
      if q = t then resolvingFactor π e b q else 0 := by
  exact TN93Mixture.quartet_score_exact hπ e b q t

theorem resolvingFactor_pos_of_conditions {π : State → ℝ} (hπ : stationary π)
    (e : Leaf → Edge) (b : Edge) (q : Quartet)
    (hpend : 0 < pendantFactor e q) (hb : b.h < 1) : 0 < resolvingFactor π e b q := by
  exact TN93Mixture.resolvingFactor_pos_of_conditions hπ e b q hpend hb

theorem quartet_probability_nonnegative {π : State → ℝ} (hπ : stationary π)
    (e : Leaf → Edge) (b : Edge) (he : ∀ l, admissible π (e l))
    (hb : admissible π b) (q : Quartet) (p : Pattern) :
    0 ≤ quartetProbability π e b q p := by
  exact TN93Mixture.quartet_probability_nonnegative hπ e b he hb q p

theorem quartet_probability_sum_one {π : State → ℝ} (hπ : stationary π)
    (e : Leaf → Edge) (b : Edge) (q : Quartet) :
    (∑ p : Pattern, quartetProbability π e b q p) = 1 := by
  exact TN93Mixture.quartet_probability_sum_one hπ e b q

theorem quartet_leaf_marginal {π : State → ℝ} (hπ : stationary π)
    (e : Leaf → Edge) (b : Edge) (q : Quartet) (l : Leaf) (s : State) :
    marginal (quartetProbability π e b q) l s = π s := by
  exact TN93Mixture.quartet_leaf_marginal hπ e b q l s

theorem finite_mixture_score_exact {m : ℕ} {π : State → ℝ} (hπ : stationary π)
    (w : Fin m → ℝ) (e : Fin m → Leaf → Edge) (b : Fin m → Edge) (q t : Quartet) :
    score π (mixture w (fun k => quartetProbability π (e k) (b k) q)) t =
      if q = t then ∑ k : Fin m, w k * resolvingFactor π (e k) (b k) q else 0 := by
  exact TN93Mixture.finite_mixture_score_exact hπ w e b q t

theorem mixture_probability_nonnegative {m : ℕ} {π : State → ℝ} (hπ : stationary π)
    (w : Fin m → ℝ) (hw : mixingWeights w)
    (e : Fin m → Leaf → Edge) (b : Fin m → Edge)
    (he : ∀ k l, admissible π (e k l)) (hb : ∀ k, admissible π (b k)) (q : Quartet)
    (p : Pattern) : 0 ≤ mixture w (fun k => quartetProbability π (e k) (b k) q) p := by
  exact TN93Mixture.mixture_probability_nonnegative hπ w hw e b he hb q p

theorem mixture_probability_sum_one {m : ℕ} {π : State → ℝ} (hπ : stationary π)
    (w : Fin m → ℝ) (hw : mixingWeights w)
    (e : Fin m → Leaf → Edge) (b : Fin m → Edge) (q : Quartet) :
    (∑ p : Pattern, mixture w (fun k => quartetProbability π (e k) (b k) q) p) = 1 := by
  exact TN93Mixture.mixture_probability_sum_one hπ w hw e b q

theorem mixture_leaf_marginal {m : ℕ} {π : State → ℝ} (hπ : stationary π)
    (w : Fin m → ℝ) (hw : mixingWeights w)
    (e : Fin m → Leaf → Edge) (b : Fin m → Edge) (q : Quartet) (l : Leaf) (s : State) :
    marginal (mixture w (fun k => quartetProbability π (e k) (b k) q)) l s = π s := by
  exact TN93Mixture.mixture_leaf_marginal hπ w hw e b q l s

theorem mixture_pooled_stationary {m : ℕ} {π : State → ℝ} (hπ : stationary π)
    (w : Fin m → ℝ) (hw : mixingWeights w)
    (e : Fin m → Leaf → Edge) (b : Fin m → Edge) (q : Quartet) :
    pooledStationary (mixture w (fun k => quartetProbability π (e k) (b k) q)) = π := by
  exact TN93Mixture.mixture_pooled_stationary hπ w hw e b q

theorem mixture_detects_of_conditions {m : ℕ} {π : State → ℝ} (hπ : stationary π)
    (w : Fin m → ℝ) (hw : mixingWeights w)
    (e : Fin m → Leaf → Edge) (b : Fin m → Edge) (q : Quartet)
    (he : ∀ k, 0 < pendantFactor (e k) q) (hb : ∀ k, (b k).h < 1) :
    0 < score π (mixture w (fun k => quartetProbability π (e k) (b k) q)) q ∧
    ∀ t : Quartet, t ≠ q →
      score π (mixture w (fun k => quartetProbability π (e k) (b k) q)) t = 0 := by
  exact TN93Mixture.mixture_detects_of_conditions hπ w hw e b q he hb

theorem mixture_detects {m : ℕ} {π : State → ℝ} (hπ : stationary π)
    (w : Fin m → ℝ) (hw : mixingWeights w)
    (e : Fin m → Leaf → Edge) (b : Fin m → Edge)
    (he : ∀ k l, strictEdge π (e k l)) (hb : ∀ k, strictEdge π (b k)) (q : Quartet) :
    0 < score π (mixture w (fun k => quartetProbability π (e k) (b k) q)) q ∧
    ∀ t : Quartet, t ≠ q →
      score π (mixture w (fun k => quartetProbability π (e k) (b k) q)) t = 0 := by
  exact TN93Mixture.mixture_detects hπ w hw e b he hb q

theorem mixture_stationary_identifiable {m n : ℕ} {π ρ : State → ℝ}
    (hπ : stationary π) (hρ : stationary ρ)
    (w : Fin m → ℝ) (hw : mixingWeights w) (z : Fin n → ℝ) (hz : mixingWeights z)
    (e : Fin m → Leaf → Edge) (b : Fin m → Edge)
    (f : Fin n → Leaf → Edge) (c : Fin n → Edge) (q t : Quartet)
    (heq : mixture w (fun k => quartetProbability π (e k) (b k) q) =
      mixture z (fun k => quartetProbability ρ (f k) (c k) t)) : π = ρ := by
  exact TN93Mixture.mixture_stationary_identifiable hπ hρ w hw z hz e b f c q t heq

theorem mixture_topology_identifiable_of_conditions {m n : ℕ} {π ρ : State → ℝ}
    (hπ : stationary π) (hρ : stationary ρ)
    (w : Fin m → ℝ) (hw : mixingWeights w) (z : Fin n → ℝ) (hz : mixingWeights z)
    (e : Fin m → Leaf → Edge) (b : Fin m → Edge)
    (f : Fin n → Leaf → Edge) (c : Fin n → Edge) (q t : Quartet)
    (he : ∀ k, 0 < pendantFactor (e k) q) (hb : ∀ k, (b k).h < 1)
    (hf : ∀ k, 0 < pendantFactor (f k) t) (hc : ∀ k, (c k).h < 1)
    (heq : mixture w (fun k => quartetProbability π (e k) (b k) q) =
      mixture z (fun k => quartetProbability ρ (f k) (c k) t)) : π = ρ ∧ q = t := by
  exact TN93Mixture.mixture_topology_identifiable_of_conditions hπ hρ w hw z hz e b f c q t he hb hf hc heq

theorem mixture_topology_identifiable {m n : ℕ} {π ρ : State → ℝ}
    (hπ : stationary π) (hρ : stationary ρ)
    (w : Fin m → ℝ) (hw : mixingWeights w) (z : Fin n → ℝ) (hz : mixingWeights z)
    (e : Fin m → Leaf → Edge) (b : Fin m → Edge)
    (f : Fin n → Leaf → Edge) (c : Fin n → Edge)
    (he : ∀ k l, strictEdge π (e k l)) (hb : ∀ k, strictEdge π (b k))
    (hf : ∀ k l, strictEdge ρ (f k l)) (hc : ∀ k, strictEdge ρ (c k)) (q t : Quartet)
    (heq : mixture w (fun k => quartetProbability π (e k) (b k) q) =
      mixture z (fun k => quartetProbability ρ (f k) (c k) t)) : π = ρ ∧ q = t := by
  exact TN93Mixture.mixture_topology_identifiable hπ hρ w hw z hz e b f c he hb hf hc q t heq

theorem score_margin_stability (S E : Quartet → ℝ) (q : Quartet) (Δ : ℝ)
    (hΔ : 0 < Δ) (hq : S q = Δ) (hzero : ∀ t, t ≠ q → S t = 0)
    (herr : ∀ t, |E t - S t| < Δ / 2) :
    ∀ t, t ≠ q → E t < E q := by
  exact TN93Mixture.score_margin_stability S E q Δ hΔ hq hzero herr

theorem score_tendsto {πn : ℕ → State → ℝ} {π : State → ℝ}
    {Pn : ℕ → Law} {P : Law}
    (hπ : ∀ s, Tendsto (fun n => πn n s) atTop (𝓝 (π s)))
    (hP : ∀ p, Tendsto (fun n => Pn n p) atTop (𝓝 (P p)))
    (hne : ∀ s, π s ≠ 0) (q : Quartet) :
    Tendsto (fun n => score (πn n) (Pn n) q) atTop (𝓝 (score π P q)) := by
  exact TN93Mixture.score_tendsto hπ hP hne q

theorem pooled_stationary_tendsto {Pn : ℕ → Law} {P : Law}
    (hP : ∀ p, Tendsto (fun n => Pn n p) atTop (𝓝 (P p))) (s : State) :
    Tendsto (fun n => pooledStationary (Pn n) s) atTop (𝓝 (pooledStationary P s)) := by
  exact TN93Mixture.pooled_stationary_tendsto hP s

theorem smoothed_stationary_tendsto {Pn : ℕ → Law} {P : Law} {εn : ℕ → ℝ}
    (hP : ∀ p, Tendsto (fun n => Pn n p) atTop (𝓝 (P p)))
    (hε : Tendsto εn atTop (𝓝 0)) (s : State) :
    Tendsto (fun n => smoothedStationary (Pn n) (εn n) s) atTop (𝓝 (pooledStationary P s)) := by
  exact TN93Mixture.smoothed_stationary_tendsto hP hε s

theorem plugin_score_tendsto {Pn : ℕ → Law} {P : Law}
    (hP : ∀ p, Tendsto (fun n => Pn n p) atTop (𝓝 (P p)))
    (hne : ∀ s, pooledStationary P s ≠ 0) (q : Quartet) :
    Tendsto (fun n => pluginScore (Pn n) q) atTop (𝓝 (pluginScore P q)) := by
  exact TN93Mixture.plugin_score_tendsto hP hne q

theorem score_eventual_argmax {Sn : ℕ → Quartet → ℝ} {S : Quartet → ℝ}
    (q : Quartet) (hpos : 0 < S q) (hzero : ∀ t, t ≠ q → S t = 0)
    (hconv : ∀ t, Tendsto (fun n => Sn n t) atTop (𝓝 (S t))) :
    ∀ᶠ n in atTop, ∀ t : Quartet, t ≠ q → Sn n t < Sn n q := by
  exact TN93Mixture.score_eventual_argmax q hpos hzero hconv

theorem mixture_empirical_eventually {m : ℕ} {π : State → ℝ} (hπ : stationary π)
    (w : Fin m → ℝ) (hw : mixingWeights w)
    (e : Fin m → Leaf → Edge) (b : Fin m → Edge)
    (he : ∀ k l, strictEdge π (e k l)) (hb : ∀ k, strictEdge π (b k)) (q : Quartet)
    (Pn : ℕ → Law) (εn : ℕ → ℝ)
    (hP : ∀ p, Tendsto (fun n => Pn n p) atTop
      (𝓝 (mixture w (fun k => quartetProbability π (e k) (b k) q) p)))
    (hε : Tendsto εn atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ t : Quartet, t ≠ q →
      smoothedScore (Pn n) (εn n) t < smoothedScore (Pn n) (εn n) q := by
  exact TN93Mixture.mixture_empirical_eventually hπ w hw e b he hb q Pn εn hP hε

end TN93MixtureChallenge
