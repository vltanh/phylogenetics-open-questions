import Mathlib

/- Independent statement environment; deliberate challenge holes only. -/

-- BEGIN COPY Defs.lean
noncomputable section
open scoped BigOperators
open Filter Topology

namespace TN93Mixture

abbrev State := Fin 4
abbrev Leaf := Fin 4
abbrev Quartet := Fin 3
abbrev Pattern := State × State × State × State
abbrev Law := Pattern → ℝ

/-- State order is A,G,C,T. -/
def stationary (π : State → ℝ) : Prop :=
  (∀ i, 0 < π i) ∧ ∑ i : State, π i = 1

def massR (π : State → ℝ) : ℝ := π 0 + π 1
def massY (π : State → ℝ) : ℝ := π 2 + π 3

structure Edge where
  h : ℝ
  r : ℝ
  y : ℝ

/-- Sufficient spectral inequalities for a nonnegative stochastic kernel. -/
def admissible (π : State → ℝ) (e : Edge) : Prop :=
  0 ≤ e.h ∧ e.h ≤ 1 ∧ 0 ≤ e.r ∧ e.r ≤ massR π + massY π * e.h ∧
  0 ≤ e.y ∧ e.y ≤ massY π + massR π * e.h

def strictEdge (π : State → ℝ) (e : Edge) : Prop :=
  admissible π e ∧ e.h < 1 ∧ 0 < e.r ∧ 0 < e.y

/-- Standard positive-rate TN93 eigenvalue parametrization. -/
def tn93Edge (π : State → ℝ) (αR αY β t : ℝ) : Edge where
  h := Real.exp (-β * t)
  r := Real.exp (-(αR * massR π + β * massY π) * t)
  y := Real.exp (-(αY * massY π + β * massR π) * t)

/-- Explicit TN93 transition formula; no expectation identities are assumed. -/
def kernel (π : State → ℝ) (e : Edge) (i j : State) : ℝ :=
  if i.val < 2 then
    if j.val < 2 then
      π j / massR π * (massR π + massY π * e.h) +
        e.r * ((if i = j then 1 else 0) - π j / massR π)
    else (1 - e.h) * π j
  else
    if j.val < 2 then (1 - e.h) * π j
    else
      π j / massY π * (massY π + massR π * e.h) +
        e.y * ((if i = j then 1 else 0) - π j / massY π)

def u (π : State → ℝ) : State → ℝ := ![1 / π 0, -(1 / π 1), 0, 0]
def v (π : State → ℝ) : State → ℝ := ![0, 0, 1 / π 2, -(1 / π 3)]
def normU (π : State → ℝ) : ℝ := 1 / π 0 + 1 / π 1
def normV (π : State → ℝ) : ℝ := 1 / π 2 + 1 / π 3

def act (π : State → ℝ) (e : Edge) (w : State → ℝ) (i : State) : ℝ :=
  ∑ j : State, kernel π e i j * w j

def entry (p : Pattern) : Leaf → State := ![p.1, p.2.1, p.2.2.1, p.2.2.2]

def product (w : Leaf → State → ℝ) (p : Pattern) : ℝ :=
  w 0 p.1 * w 1 p.2.1 * w 2 p.2.2.1 * w 3 p.2.2.2

def expectation (P : Law) (w : Leaf → State → ℝ) : ℝ :=
  ∑ p : Pattern, P p * product w p

/-- Splits are 12|34,13|24,14|23. -/
def parent (q : Quartet) (i j : State) : Leaf → State :=
  ![![i, i, j, j], ![i, j, i, j], ![i, j, j, i]] q

def quartetProbability (π : State → ℝ) (e : Leaf → Edge) (b : Edge)
    (q : Quartet) (p : Pattern) : ℝ :=
  ∑ i : State, ∑ j : State,
    π i * kernel π b i j * product (fun l => kernel π (e l) (parent q i j l)) p

def contrasts (π : State → ℝ) (q : Quartet) : Leaf → State → ℝ :=
  ![![u π, u π, v π, v π], ![u π, v π, u π, v π],
    ![u π, v π, v π, u π]] q

def score (π : State → ℝ) (P : Law) (q : Quartet) : ℝ :=
  expectation P (contrasts π q)

def pendantFactor (e : Leaf → Edge) : Quartet → ℝ :=
  ![(e 0).r * (e 1).r * (e 2).y * (e 3).y,
    (e 0).r * (e 1).y * (e 2).r * (e 3).y,
    (e 0).r * (e 1).y * (e 2).y * (e 3).r]

def resolvingFactor (π : State → ℝ) (e : Leaf → Edge) (b : Edge) (q : Quartet) : ℝ :=
  pendantFactor e q * (1 - b.h) * normU π * normV π

def mixture {m : ℕ} (w : Fin m → ℝ) (P : Fin m → Law) : Law :=
  fun p => ∑ k : Fin m, w k * P k p

def mixingWeights {m : ℕ} (w : Fin m → ℝ) : Prop :=
  (∀ k, 0 ≤ w k) ∧ ∑ k : Fin m, w k = 1

def marginal (P : Law) (l : Leaf) (s : State) : ℝ :=
  ∑ p : Pattern, if entry p l = s then P p else 0

def pooledStationary (P : Law) (s : State) : ℝ :=
  (∑ l : Leaf, marginal P l s) / 4

def pluginScore (P : Law) (q : Quartet) : ℝ := score (pooledStationary P) P q

/-- For empirical frequencies from N sites, ε=1/(8N) gives one-half pseudocount per base. -/
def smoothedStationary (P : Law) (ε : ℝ) (s : State) : ℝ :=
  (pooledStationary P s + ε) / (1 + 4 * ε)

def smoothedScore (P : Law) (ε : ℝ) (q : Quartet) : ℝ :=
  score (smoothedStationary P ε) P q

end TN93Mixture
-- END COPY Defs.lean

noncomputable section
open scoped BigOperators
open Filter Topology
open TN93Mixture

namespace TN93MixtureChallenge

theorem kernel_row_sum {π : State → ℝ} (hπ : stationary π) (e : Edge) (i : State) :
    ∑ j : State, kernel π e i j = 1 := by
  sorry

theorem kernel_nonnegative {π : State → ℝ} (hπ : stationary π) {e : Edge}
    (he : admissible π e) (i j : State) : 0 ≤ kernel π e i j := by
  sorry

theorem detailed_balance {π : State → ℝ} (e : Edge) (i j : State) :
    π i * kernel π e i j = π j * kernel π e j i := by
  sorry

theorem stationary_kernel {π : State → ℝ} (hπ : stationary π) (e : Edge) (j : State) :
    ∑ i : State, π i * kernel π e i j = π j := by
  sorry

theorem tn93_edge_admissible {π : State → ℝ} (hπ : stationary π)
    (αR αY β t : ℝ) (hαR : 0 ≤ αR) (hαY : 0 ≤ αY) (hβ : 0 ≤ β) (ht : 0 ≤ t) :
    admissible π (tn93Edge π αR αY β t) := by
  sorry

theorem tn93_edge_strict {π : State → ℝ} (hπ : stationary π)
    (αR αY β t : ℝ) (hαR : 0 ≤ αR) (hαY : 0 ≤ αY) (hβ : 0 < β) (ht : 0 < t) :
    strictEdge π (tn93Edge π αR αY β t) := by
  sorry

theorem eigen_u {π : State → ℝ} (hπ : stationary π) (e : Edge) (i : State) :
    act π e (u π) i = e.r * u π i := by
  sorry

theorem eigen_v {π : State → ℝ} (hπ : stationary π) (e : Edge) (i : State) :
    act π e (v π) i = e.y * v π i := by
  sorry

theorem disjoint_uv (π : State → ℝ) (i : State) : u π i * v π i = 0 := by
  sorry

theorem internal_moment {π : State → ℝ} (hπ : stationary π) (b : Edge) :
    (∑ i : State, ∑ j : State, π i * kernel π b i j * (u π i) ^ 2 * (v π j) ^ 2) =
      (1 - b.h) * normU π * normV π := by
  sorry

theorem expectation_factor (π : State → ℝ) (e : Leaf → Edge) (b : Edge)
    (q : Quartet) (w : Leaf → State → ℝ) :
    expectation (quartetProbability π e b q) w =
      ∑ i : State, ∑ j : State, π i * kernel π b i j *
        (act π (e 0) (w 0) (parent q i j 0) *
         act π (e 1) (w 1) (parent q i j 1) *
         act π (e 2) (w 2) (parent q i j 2) *
         act π (e 3) (w 3) (parent q i j 3)) := by
  sorry

theorem quartet_score_exact {π : State → ℝ} (hπ : stationary π)
    (e : Leaf → Edge) (b : Edge) (q t : Quartet) :
    score π (quartetProbability π e b q) t =
      if q = t then resolvingFactor π e b q else 0 := by
  sorry

theorem resolvingFactor_pos_of_conditions {π : State → ℝ} (hπ : stationary π)
    (e : Leaf → Edge) (b : Edge) (q : Quartet)
    (hpend : 0 < pendantFactor e q) (hb : b.h < 1) : 0 < resolvingFactor π e b q := by
  sorry

theorem quartet_probability_nonnegative {π : State → ℝ} (hπ : stationary π)
    (e : Leaf → Edge) (b : Edge) (he : ∀ l, admissible π (e l))
    (hb : admissible π b) (q : Quartet) (p : Pattern) :
    0 ≤ quartetProbability π e b q p := by
  sorry

theorem quartet_probability_sum_one {π : State → ℝ} (hπ : stationary π)
    (e : Leaf → Edge) (b : Edge) (q : Quartet) :
    (∑ p : Pattern, quartetProbability π e b q p) = 1 := by
  sorry

theorem quartet_leaf_marginal {π : State → ℝ} (hπ : stationary π)
    (e : Leaf → Edge) (b : Edge) (q : Quartet) (l : Leaf) (s : State) :
    marginal (quartetProbability π e b q) l s = π s := by
  sorry

theorem finite_mixture_score_exact {m : ℕ} {π : State → ℝ} (hπ : stationary π)
    (w : Fin m → ℝ) (e : Fin m → Leaf → Edge) (b : Fin m → Edge) (q t : Quartet) :
    score π (mixture w (fun k => quartetProbability π (e k) (b k) q)) t =
      if q = t then ∑ k : Fin m, w k * resolvingFactor π (e k) (b k) q else 0 := by
  sorry

theorem mixture_probability_nonnegative {m : ℕ} {π : State → ℝ} (hπ : stationary π)
    (w : Fin m → ℝ) (hw : mixingWeights w)
    (e : Fin m → Leaf → Edge) (b : Fin m → Edge)
    (he : ∀ k l, admissible π (e k l)) (hb : ∀ k, admissible π (b k)) (q : Quartet)
    (p : Pattern) : 0 ≤ mixture w (fun k => quartetProbability π (e k) (b k) q) p := by
  sorry

theorem mixture_probability_sum_one {m : ℕ} {π : State → ℝ} (hπ : stationary π)
    (w : Fin m → ℝ) (hw : mixingWeights w)
    (e : Fin m → Leaf → Edge) (b : Fin m → Edge) (q : Quartet) :
    (∑ p : Pattern, mixture w (fun k => quartetProbability π (e k) (b k) q) p) = 1 := by
  sorry

theorem mixture_leaf_marginal {m : ℕ} {π : State → ℝ} (hπ : stationary π)
    (w : Fin m → ℝ) (hw : mixingWeights w)
    (e : Fin m → Leaf → Edge) (b : Fin m → Edge) (q : Quartet) (l : Leaf) (s : State) :
    marginal (mixture w (fun k => quartetProbability π (e k) (b k) q)) l s = π s := by
  sorry

theorem mixture_pooled_stationary {m : ℕ} {π : State → ℝ} (hπ : stationary π)
    (w : Fin m → ℝ) (hw : mixingWeights w)
    (e : Fin m → Leaf → Edge) (b : Fin m → Edge) (q : Quartet) :
    pooledStationary (mixture w (fun k => quartetProbability π (e k) (b k) q)) = π := by
  sorry

theorem mixture_detects_of_conditions {m : ℕ} {π : State → ℝ} (hπ : stationary π)
    (w : Fin m → ℝ) (hw : mixingWeights w)
    (e : Fin m → Leaf → Edge) (b : Fin m → Edge) (q : Quartet)
    (he : ∀ k, 0 < pendantFactor (e k) q) (hb : ∀ k, (b k).h < 1) :
    0 < score π (mixture w (fun k => quartetProbability π (e k) (b k) q)) q ∧
    ∀ t : Quartet, t ≠ q →
      score π (mixture w (fun k => quartetProbability π (e k) (b k) q)) t = 0 := by
  sorry

theorem mixture_detects {m : ℕ} {π : State → ℝ} (hπ : stationary π)
    (w : Fin m → ℝ) (hw : mixingWeights w)
    (e : Fin m → Leaf → Edge) (b : Fin m → Edge)
    (he : ∀ k l, strictEdge π (e k l)) (hb : ∀ k, strictEdge π (b k)) (q : Quartet) :
    0 < score π (mixture w (fun k => quartetProbability π (e k) (b k) q)) q ∧
    ∀ t : Quartet, t ≠ q →
      score π (mixture w (fun k => quartetProbability π (e k) (b k) q)) t = 0 := by
  sorry

theorem mixture_stationary_identifiable {m n : ℕ} {π ρ : State → ℝ}
    (hπ : stationary π) (hρ : stationary ρ)
    (w : Fin m → ℝ) (hw : mixingWeights w) (z : Fin n → ℝ) (hz : mixingWeights z)
    (e : Fin m → Leaf → Edge) (b : Fin m → Edge)
    (f : Fin n → Leaf → Edge) (c : Fin n → Edge) (q t : Quartet)
    (heq : mixture w (fun k => quartetProbability π (e k) (b k) q) =
      mixture z (fun k => quartetProbability ρ (f k) (c k) t)) : π = ρ := by
  sorry

theorem mixture_topology_identifiable_of_conditions {m n : ℕ} {π ρ : State → ℝ}
    (hπ : stationary π) (hρ : stationary ρ)
    (w : Fin m → ℝ) (hw : mixingWeights w) (z : Fin n → ℝ) (hz : mixingWeights z)
    (e : Fin m → Leaf → Edge) (b : Fin m → Edge)
    (f : Fin n → Leaf → Edge) (c : Fin n → Edge) (q t : Quartet)
    (he : ∀ k, 0 < pendantFactor (e k) q) (hb : ∀ k, (b k).h < 1)
    (hf : ∀ k, 0 < pendantFactor (f k) t) (hc : ∀ k, (c k).h < 1)
    (heq : mixture w (fun k => quartetProbability π (e k) (b k) q) =
      mixture z (fun k => quartetProbability ρ (f k) (c k) t)) : π = ρ ∧ q = t := by
  sorry

theorem mixture_topology_identifiable {m n : ℕ} {π ρ : State → ℝ}
    (hπ : stationary π) (hρ : stationary ρ)
    (w : Fin m → ℝ) (hw : mixingWeights w) (z : Fin n → ℝ) (hz : mixingWeights z)
    (e : Fin m → Leaf → Edge) (b : Fin m → Edge)
    (f : Fin n → Leaf → Edge) (c : Fin n → Edge)
    (he : ∀ k l, strictEdge π (e k l)) (hb : ∀ k, strictEdge π (b k))
    (hf : ∀ k l, strictEdge ρ (f k l)) (hc : ∀ k, strictEdge ρ (c k)) (q t : Quartet)
    (heq : mixture w (fun k => quartetProbability π (e k) (b k) q) =
      mixture z (fun k => quartetProbability ρ (f k) (c k) t)) : π = ρ ∧ q = t := by
  sorry

theorem score_margin_stability (S E : Quartet → ℝ) (q : Quartet) (Δ : ℝ)
    (hΔ : 0 < Δ) (hq : S q = Δ) (hzero : ∀ t, t ≠ q → S t = 0)
    (herr : ∀ t, |E t - S t| < Δ / 2) :
    ∀ t, t ≠ q → E t < E q := by
  sorry

theorem score_tendsto {πn : ℕ → State → ℝ} {π : State → ℝ}
    {Pn : ℕ → Law} {P : Law}
    (hπ : ∀ s, Tendsto (fun n => πn n s) atTop (𝓝 (π s)))
    (hP : ∀ p, Tendsto (fun n => Pn n p) atTop (𝓝 (P p)))
    (hne : ∀ s, π s ≠ 0) (q : Quartet) :
    Tendsto (fun n => score (πn n) (Pn n) q) atTop (𝓝 (score π P q)) := by
  sorry

theorem pooled_stationary_tendsto {Pn : ℕ → Law} {P : Law}
    (hP : ∀ p, Tendsto (fun n => Pn n p) atTop (𝓝 (P p))) (s : State) :
    Tendsto (fun n => pooledStationary (Pn n) s) atTop (𝓝 (pooledStationary P s)) := by
  sorry

theorem smoothed_stationary_tendsto {Pn : ℕ → Law} {P : Law} {εn : ℕ → ℝ}
    (hP : ∀ p, Tendsto (fun n => Pn n p) atTop (𝓝 (P p)))
    (hε : Tendsto εn atTop (𝓝 0)) (s : State) :
    Tendsto (fun n => smoothedStationary (Pn n) (εn n) s) atTop (𝓝 (pooledStationary P s)) := by
  sorry

theorem plugin_score_tendsto {Pn : ℕ → Law} {P : Law}
    (hP : ∀ p, Tendsto (fun n => Pn n p) atTop (𝓝 (P p)))
    (hne : ∀ s, pooledStationary P s ≠ 0) (q : Quartet) :
    Tendsto (fun n => pluginScore (Pn n) q) atTop (𝓝 (pluginScore P q)) := by
  sorry

theorem score_eventual_argmax {Sn : ℕ → Quartet → ℝ} {S : Quartet → ℝ}
    (q : Quartet) (hpos : 0 < S q) (hzero : ∀ t, t ≠ q → S t = 0)
    (hconv : ∀ t, Tendsto (fun n => Sn n t) atTop (𝓝 (S t))) :
    ∀ᶠ n in atTop, ∀ t : Quartet, t ≠ q → Sn n t < Sn n q := by
  sorry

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
  sorry

end TN93MixtureChallenge
