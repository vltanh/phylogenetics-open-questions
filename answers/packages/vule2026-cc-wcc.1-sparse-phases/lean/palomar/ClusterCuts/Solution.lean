module

public import ClusterCuts.Main

@[expose] public noncomputable section

namespace ClusterCutsChallenge

open ClusterCuts Finset Filter Real
open scoped BigOperators Classical Topology Real

theorem threshold_cut_output {V : Type*} [DecidableEq V]
    (w : V → V → ℝ) (nonneg : ∀ u v, 0 ≤ w u v) (k : ℝ)
    (S : Finset V) (output : Finset (Finset V))
    (nonempty : S.Nonempty) (run : RefinesByCut w k S output) :
    ∀ U, U ∈ output ↔ maximalRobust w k S U := by
  exact ClusterCuts.threshold_cut_output w nonneg k S output nonempty run

theorem fixed_cut_output {V : Type*} [DecidableEq V]
    (w : V → V → ℝ) (_symm : ∀ u v, w u v = w v u)
    (nonneg : ∀ u v, 0 ≤ w u v) (k : ℝ)
    (S : Finset V) (output : Finset (Finset V))
    (nonempty : S.Nonempty) (run : RefinesByMinCut w (fun _ => k) S output) :
    ∀ U, U ∈ output ↔ maximalRobust w k S U := by
  exact ClusterCuts.fixed_cut_output w _symm nonneg k S output nonempty run

theorem ari_change (N T P X A B : ℝ) (hB : 0 < B)
    (before : 0 < ariDenominator N T P) (after : 0 < ariDenominator N T (P - B)) :
    ari N T (P - B) (X - A) - ari N T P X =
      B / ariDenominator N T (P - B) *
        (T / N + ari N T P X * (1/2 - T/N) - A/B) := by
  exact ClusterCuts.ari_change N T P X A B hB before after

theorem ari_refinement (N T P X A B : ℝ) (_Npos : 0 < N) (Bpos : 0 < B)
    (old : 0 < ariDenominator N T P) (new : 0 < ariDenominator N T (P - B)) :
    ari N T P X < ari N T (P - B) (X - A) ↔
      A / B < T / N + ari N T P X * (1 / 2 - T / N) := by
  exact ClusterCuts.ari_refinement N T P X A B _Npos Bpos old new

theorem schedule_independent {V : Type*} [DecidableEq V]
    (w : V → V → ℝ) (nonneg : ∀ u v, 0 ≤ w u v) (k : ℝ)
    (S : Finset V) (L R : Finset (Finset V)) (nonempty : S.Nonempty)
    (left : RefinesByCut w k S L) (right : RefinesByCut w k S R) : L = R := by
  exact ClusterCuts.schedule_independent w nonneg k S L R nonempty left right

theorem rounded_mean (c a C : ℝ) (k : ℕ → ℝ) (hc : 0 < c) (ha : c < a)
    (root : degreeRate c a = 1)
    (bounded : ∀ᶠ m in atTop, |k m - (c * log (m : ℝ) +
      (1 / (2 * log (a / c))) * log (log (m : ℝ)))| ≤ C) :
    Tendsto (fun m : ℕ => exp (-((m:ℝ) * binTail (m-1) (a * log (m:ℝ)/m) (k m))) -
      exp (-(a/(a-c) / √(2*π*c) * (a/c)^((⌊k m⌋₊:ℝ) - c*log m -
        (1/(2*log (a/c)))*log (log m))))) atTop (𝓝 0) := by
  exact ClusterCuts.rounded_mean c a C k hc ha root bounded

theorem er_rounded_boundary (c a C : ℝ) (k : ℕ → ℝ) (hc : 0 < c) (ha : c < a)
    (root : degreeRate c a = 1)
    (bounded : ∀ᶠ m in atTop, |k m - (c * log (m : ℝ) +
      (1 / (2 * log (a / c))) * log (log (m : ℝ)))| ≤ C) :
    Tendsto (fun m : ℕ => erProbability m a (k m) -
      exp (-(a/(a-c) / √(2*π*c) * (a/c)^((⌊k m⌋₊:ℝ) - c*log m -
        (1/(2*log (a/c)))*log (log m))))) atTop (𝓝 0) := by
  exact ClusterCuts.er_rounded_boundary c a C k hc ha root bounded

theorem robust_zero_iff_preconnected {V : Type*} [DecidableEq V] [Fintype V]
    (G : Finset (V × V)) :
    Robust (weightGraph G) 0 Finset.univ ↔
      (SimpleGraph.fromRel (fun x y => (x,y) ∈ G)).Preconnected := by
  exact ClusterCuts.robust_zero_iff_preconnected G

theorem cc_degree_choice (a : ℝ) (ha : 1 < a) :
    ∃ c : ℝ, 0 < c ∧ c < a ∧ degreeRate c a = 1 := by
  exact ClusterCuts.cc_degree_choice a ha

theorem er_threshold_mono (m : ℕ) (a k l : ℝ)
    (hp : a * Real.log (m:ℝ) / m ∈ Set.Icc 0 1) (hkl : k ≤ l) :
    erProbability m a l ≤ erProbability m a k := by
  exact ClusterCuts.er_threshold_mono m a k l hp hkl

theorem er_cc_threshold (a : ℝ) (ha : 1 < a) :
    Tendsto (fun m : ℕ => erProbability m a 0) atTop (nhds 1) := by
  exact ClusterCuts.er_cc_threshold a ha

theorem er_cc_subcritical (a : ℝ) (ha : 0 < a) (h1 : a < 1) :
    Tendsto (fun m : ℕ => erProbability m a 0) atTop (nhds 0) := by
  exact ClusterCuts.er_cc_subcritical a ha h1

theorem er_cc_probability (m : ℕ) (a : ℝ) :
    independentEdgeProbability (edgeUniverse (V := Fin m) (· < ·))
      (fun _ _ => a * Real.log (m : ℝ) / m)
      (fun G => (SimpleGraph.fromRel (fun x y => (x,y) ∈ G)).Preconnected) =
        erProbability m a 0 := by
  exact ClusterCuts.er_cc_probability m a

theorem er_preconnected_limit (a : ℝ) (ha : 0 < a) (away : a ≠ 1) :
    Tendsto (fun m : ℕ =>
      independentEdgeProbability (edgeUniverse (V := Fin m) (· < ·))
        (fun _ _ => a * Real.log (m : ℝ) / m)
        (fun G => (SimpleGraph.fromRel (fun x y => (x,y) ∈ G)).Preconnected))
      atTop (nhds (if 1 < a then 1 else 0)) := by
  exact ClusterCuts.er_preconnected_limit a ha away

theorem uniform_selection_le {α : Type*} (Ω : Finset α) (f : α → ℝ)
    (δ : ℝ) (hδ : 0 ≤ δ) (selected : α → Prop)
    (only : ∀ x ∈ Ω, selected x → rankValue Ω f x ≤ δ) :
    uniformChance Ω selected ≤ δ := by
  exact ClusterCuts.uniform_selection_le Ω f δ hδ selected only

theorem rank_valid {α : Type*} (Ω : Finset α) (f : α → ℝ) (δ : ℝ) (hδ : 0 ≤ δ) :
    uniformChance Ω (fun x => rankValue Ω f x ≤ δ) ≤ δ := by
  exact ClusterCuts.rank_valid Ω f δ hδ

theorem fixed_count_selection_le {E : Type} (U : Finset E) (n : ℕ) (f : Finset E → ℝ)
    (δ : ℝ) (hδ : 0 ≤ δ) (selected : Finset E → Prop)
    (only : ∀ G ⊆ U, selected G → edgeRank U f G ≤ δ) :
    uniformChance (U.powersetCard n) selected ≤ δ := by
  exact ClusterCuts.fixed_count_selection_le U n f δ hδ selected only

theorem fixed_count_law {E : Type} [DecidableEq E] (U : Finset E) (q : ℝ)
    (n : ℕ) (event : Finset E → Prop) :
    chance U (fun _ => q) (fun G => G.card = n ∧ event G) =
      uniformChance (U.powersetCard n) event * chance U (fun _ => q) (fun G => G.card = n) := by
  exact ClusterCuts.fixed_count_law U q n event

theorem homogeneous_selection_le {E : Type} [DecidableEq E] (U : Finset E)
    (q : ℝ) (hq : q ∈ Set.Icc 0 1) (f : Finset E → ℝ)
    (δ : ℝ) (hδ : 0 ≤ δ) (selected : Finset E → Prop)
    (only : ∀ G ⊆ U, selected G → edgeRank U f G ≤ δ) :
    chance U (fun _ => q) selected ≤ δ := by
  exact ClusterCuts.homogeneous_selection_le U q hq f δ hδ selected only

theorem splitScore_zero_iff {V : Type} [DecidableEq V] (S : Finset V)
    (k : ℕ → ℝ) (G : Finset (V × V)) :
    splitScore S k G = 0 ↔ ¬ Robust (weightGraph G) 0 S := by
  exact ClusterCuts.splitScore_zero_iff S k G

theorem splitScore_le_one_iff {V : Type} [DecidableEq V] (S : Finset V)
    (k : ℕ → ℝ) (G : Finset (V × V)) :
    splitScore S k G ≤ 1 ↔ ¬ Robust (weightGraph G) (max 0 (k S.card)) S := by
  exact ClusterCuts.splitScore_le_one_iff S k G

theorem calibrated_cc_iff {V : Type} [DecidableEq V] (S : Finset V)
    (U : Finset (V × V)) (k : ℕ → ℝ) (δ : ℝ) (G : Finset (V × V)) :
    calibratedRule S U k δ G = .cc ↔
      edgeRank U (splitScore S k) G ≤ δ ∧ ¬ Robust (weightGraph G) 0 S := by
  exact ClusterCuts.calibrated_cc_iff S U k δ G

theorem calibrated_wcc_iff {V : Type} [DecidableEq V] (S : Finset V)
    (U : Finset (V × V)) (k : ℕ → ℝ) (δ : ℝ) (G : Finset (V × V)) :
    calibratedRule S U k δ G = .wcc ↔
      edgeRank U (splitScore S k) G ≤ δ ∧ Robust (weightGraph G) 0 S ∧
        ¬ Robust (weightGraph G) (k S.card) S := by
  exact ClusterCuts.calibrated_wcc_iff S U k δ G

theorem calibrated_split_iff {V : Type} [DecidableEq V] (S : Finset V)
    (U : Finset (V × V)) (k : ℕ → ℝ) (δ : ℝ) (G : Finset (V × V)) :
    calibratedRule S U k δ G ≠ .retain ↔
      edgeRank U (splitScore S k) G ≤ δ ∧ ¬ Robust (weightGraph G) (max 0 (k S.card)) S := by
  exact ClusterCuts.calibrated_split_iff S U k δ G

theorem calibrated_fixed_count_le {V : Type} [DecidableEq V] (S : Finset V)
    (U : Finset (V × V)) (k : ℕ → ℝ) (δ : ℝ) (hδ : 0 ≤ δ) (n : ℕ) :
    uniformChance (U.powersetCard n) (fun G => calibratedRule S U k δ G ≠ .retain) ≤ δ := by
  exact ClusterCuts.calibrated_fixed_count_le S U k δ hδ n

theorem calibrated_false_split_le {V : Type} [DecidableEq V] (S : Finset V)
    (U : Finset (V × V)) (k : ℕ → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (q : ℝ) (hq : q ∈ Set.Icc 0 1) :
    chance U (fun _ => q) (fun G => calibratedRule S U k δ G ≠ .retain) ≤ δ := by
  exact ClusterCuts.calibrated_false_split_le S U k δ hδ q hq

theorem log10_false_split_le (m : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (q : ℝ) (hq : q ∈ Set.Icc 0 1) :
    independentEdgeProbability (edgeUniverse (V := Fin m) (· < ·)) (fun _ _ => q)
      (fun G => log10Rule m δ G ≠ .retain) ≤ δ := by
  exact ClusterCuts.log10_false_split_le m δ hδ q hq

theorem bin_log_limit (n : ℕ → ℕ) (p t : ℕ → ℝ) (x c : ℝ) (hc : 0 < c)
    (pp : ∀ᶠ m in atTop, p m ∈ Set.Icc (0 : ℝ) 1)
    (hp : Tendsto p atTop (𝓝 0))
    (mean : ∃ C : ℝ, ∀ᶠ m in atTop, |(n m : ℝ) * p m - x * Real.log (m : ℝ)| ≤ C)
    (thresh : ∃ C : ℝ, ∀ᶠ m in atTop, |t m - c * Real.log (m : ℝ)| ≤ C) :
    Tendsto (fun m => binTail (n m) (p m) (t m)) atTop
      (𝓝 (if x < c then 1 else if x = c then 1 / 2 else 0)) := by
  exact ClusterCuts.bin_log_limit n p t x c hc pp hp mean thresh

theorem degree_decoupling {V : Type} [DecidableEq V] [Fintype V]
    (U : Finset (V × V)) (p t : ℝ) (hp : 0 ≤ p) (hp1 : p < 1)
    (orient : ∀ x y : V, x ≠ y → ((x,y) ∈ U ↔ (y,x) ∉ U))
    (loopless : ∀ x : V, (x,x) ∉ U) :
    chance U (fun _ => p) (fun G => ∀ x, t < cutWeight (weightGraph G) Finset.univ {x}) -
      (1-binTail (Fintype.card V-1) p t)^Fintype.card V ∈
      Set.Icc 0 (U.card * (p * binTail (Fintype.card V-1) p t *
        binTail (Fintype.card V-1) p t / (1-p))) := by
  exact ClusterCuts.degree_decoupling U p t hp hp1 orient loopless

theorem degree_order (n : ℕ → ℕ) (t : ℕ → ℝ) (a d c : ℝ)
    (ha : 0 < a) (hd : 0 < d) (hc : 0 < c)
    (size : ∃ C : ℝ, ∀ᶠ m in atTop, |(n m : ℝ) - d * (m : ℝ)| ≤ C)
    (thresh : ∃ C : ℝ, ∀ᶠ m in atTop, |t m - c * Real.log (m : ℝ)| ≤ C)
    (regime : c < a * d) :
    Asymptotics.IsTheta atTop
      (fun m : ℕ => binTail (n m) (a * Real.log (m : ℝ) / m) (t m))
      (fun m : ℕ => (m : ℝ) ^ (-degreeRate c (a*d)) / √(Real.log (m : ℝ))) := by
  exact ClusterCuts.degree_order n t a d c ha hd hc size thresh regime

theorem degree_upper (n : ℕ → ℕ) (t : ℕ → ℝ) (a d c critical : ℝ)
    (ha : 0 < a) (hd : 0 < d) (hc : 0 < c) (hcrit : c < critical)
    (rate : degreeRate c critical = 1)
    (size : ∃ C : ℝ, ∀ᶠ m in atTop, |(n m : ℝ) - d * (m : ℝ)| ≤ C)
    (thresh : ∃ C : ℝ, ∀ᶠ m in atTop, |t m - c * Real.log (m : ℝ)| ≤ C)
    (regime : critical ≤ a * d) :
    Tendsto (fun m : ℕ => (m : ℝ) * binTail (n m) (a * Real.log (m : ℝ) / m) (t m))
      atTop (nhds 0) := by
  exact ClusterCuts.degree_upper n t a d c critical ha hd hc hcrit rate size thresh regime

theorem degree_lower (n : ℕ → ℕ) (t : ℕ → ℝ) (a d c critical : ℝ)
    (ha : 0 < a) (hd : 0 < d) (hc : 0 < c) (hcrit : c < critical)
    (rate : degreeRate c critical = 1)
    (size : ∃ C : ℝ, ∀ᶠ m in atTop, |(n m : ℝ) - d * (m : ℝ)| ≤ C)
    (thresh : ∃ C : ℝ, ∀ᶠ m in atTop, |t m - c * Real.log (m : ℝ)| ≤ C)
    (regime : a * d < critical) :
    Tendsto (fun m : ℕ => (m : ℝ) * binTail (n m) (a * Real.log (m : ℝ) / m) (t m))
      atTop atTop := by
  exact ClusterCuts.degree_lower n t a d c critical ha hd hc hcrit rate size thresh regime

theorem degree_critical (c : ℝ) (hc : 0 < c) :
    ∃ x : ℝ, c < x ∧ degreeRate c x = 1 ∧ 1 + c < x ∧
      ∀ y : ℝ, c < y → degreeRate c y = 1 → y = x := by
  exact ClusterCuts.degree_critical c hc

theorem degree_window_order (n : ℕ → ℕ) (t : ℕ → ℝ) (c a beta : ℝ) (hc : 0 < c) (hca : c < a)
    (size : ∃ C : ℝ, ∀ᶠ m in atTop, |(n m : ℝ) - (m : ℝ)| ≤ C)
    (thresh : ∃ C : ℝ, ∀ᶠ m in atTop,
      |t m - (c * Real.log (m : ℝ) + beta * Real.log (Real.log (m : ℝ)))| ≤ C) :
    Asymptotics.IsTheta atTop
      (fun m : ℕ => binTail (n m) (a * Real.log (m : ℝ) / m) (t m))
      (fun m : ℕ => (m : ℝ) ^ (-degreeRate c a) *
        Real.log (m : ℝ) ^ (beta * Real.log (a/c) - 1/2)) := by
  exact ClusterCuts.degree_window_order n t c a beta hc hca size thresh

theorem er_cut_threshold (a c critical C : ℝ) (k : ℕ → ℝ)
    (a_pos : 0 < a) (c_pos : 0 < c) (above : c < critical)
    (root : degreeRate c critical = 1)
    (bounded : ∀ᶠ m in atTop, |k m - c * Real.log (m : ℝ)| ≤ C) :
    Tendsto (fun m => erProbability m a (k m)) atTop
      (nhds (if critical ≤ a then 1 else 0)) := by
  exact ClusterCuts.er_cut_threshold a c critical C k a_pos c_pos above root bounded

theorem er_log_window (c critical beta C : ℝ) (k : ℕ → ℝ)
    (c_pos : 0 < c) (above : c < critical) (root : degreeRate c critical = 1)
    (away : beta ≠ 1 / (2 * Real.log (critical / c)))
    (bounded : ∀ᶠ m in atTop, |k m - (c * Real.log (m : ℝ) +
      beta * Real.log (Real.log (m : ℝ)))| ≤ C) :
    Tendsto (fun m => erProbability m critical (k m)) atTop
      (nhds (if beta < 1 / (2 * Real.log (critical / c)) then 1 else 0)) := by
  exact ClusterCuts.er_log_window c critical beta C k c_pos above root away bounded

theorem pair_output_iff {m : ℕ} (hm : 0 < m) (G : Finset (Vertex 2 m × Vertex 2 m))
    (threshold : ℕ → ℝ)
    (inside : ∀ i : Fin 2, ∀ n : ℕ, 1 ≤ n → n ≤ 2 →
      Robust (weightGraph G) (threshold (n*m)) (block m i))
    (output : Finset (Finset (Vertex 2 m)))
    (run : RefinesByMinCut (weightGraph G) threshold univ output) :
    output = plantedPartition 2 m ↔ interWeight (weightGraph G) 0 1 ≤ threshold (2*m) := by
  exact ClusterCuts.pair_output_iff hm G threshold inside output run

theorem pair_phase
    (c critical C : ℝ) (c_pos : 0 < c) (above : c < critical)
    (root : degreeRate c critical = 1) (a : Fin 2 → ℝ) (b : Fin 2 → Fin 2 → ℝ)
    (strong : ∀ i, critical ≤ a i) (nonneg : ∀ i j, 0 ≤ b i j)
    (threshold : ℕ → ℝ)
    (bounded : ∀ᶠ m in atTop, |threshold m - c * Real.log (m : ℝ)| ≤ C) :
    Tendsto (fun m => blockProbability m a b threshold) atTop
      (𝓝 (if b 0 1 < c then 1 else if b 0 1 = c then 1 / 2 else 0)) := by
  exact ClusterCuts.pair_phase c critical C c_pos above root a b strong nonneg threshold bounded

theorem pair_critical
    (c critical C : ℝ) (c_pos : 0 < c) (above : c < critical)
    (root : degreeRate c critical = 1) (a : Fin 2 → ℝ) (b : Fin 2 → Fin 2 → ℝ)
    (strong : ∀ i, critical ≤ a i) (nonneg : ∀ i j, 0 ≤ b i j)
    (threshold : ℕ → ℝ)
    (bounded : ∀ᶠ m in atTop, |threshold m - c * Real.log (m : ℝ)| ≤ C)
    (tie : b 0 1 = c) :
    Tendsto (fun m => blockProbability m a b threshold) atTop (𝓝 (1 / 2)) := by
  exact ClusterCuts.pair_critical c critical C c_pos above root a b strong nonneg threshold bounded tie

theorem pair_selected_phase
    (c critical C : ℝ) (c_pos : 0 < c) (above : c < critical)
    (root : degreeRate c critical = 1) (a : Fin 2 → ℝ) (b : Fin 2 → Fin 2 → ℝ)
    (strong : ∀ i, critical ≤ a i) (nonneg : ∀ i j, 0 ≤ b i j)
    (threshold : ℕ → ℝ)
    (bounded : ∀ᶠ m in atTop, |threshold m - c * Real.log (m : ℝ)| ≤ C)
    (output : (m : ℕ) → Finset (Vertex 2 m × Vertex 2 m) → Finset (Finset (Vertex 2 m)))
    (valid : ∀ᶠ m in atTop, ∀ G ⊆ allEdges 2 m,
      RefinesByMinCut (weightGraph G) threshold univ (output m G)) :
    Tendsto (fun m => chance (allEdges 2 m) (blockChance a b)
      (fun G => output m G = plantedPartition 2 m)) atTop
      (𝓝 (if b 0 1 < c then 1 else if b 0 1 = c then 1 / 2 else 0)) := by
  exact ClusterCuts.pair_selected_phase c critical C c_pos above root a b strong nonneg threshold bounded output valid

theorem pair_selected_critical
    (c critical C : ℝ) (c_pos : 0 < c) (above : c < critical)
    (root : degreeRate c critical = 1) (a : Fin 2 → ℝ) (b : Fin 2 → Fin 2 → ℝ)
    (strong : ∀ i, critical ≤ a i) (nonneg : ∀ i j, 0 ≤ b i j)
    (threshold : ℕ → ℝ)
    (bounded : ∀ᶠ m in atTop, |threshold m - c * Real.log (m : ℝ)| ≤ C)
    (tie : b 0 1 = c)
    (output : (m : ℕ) → Finset (Vertex 2 m × Vertex 2 m) → Finset (Finset (Vertex 2 m)))
    (valid : ∀ᶠ m in atTop, ∀ G ⊆ allEdges 2 m,
      RefinesByMinCut (weightGraph G) threshold univ (output m G)) :
    Tendsto (fun m => chance (allEdges 2 m) (blockChance a b)
      (fun G => output m G = plantedPartition 2 m)) atTop (𝓝 (1 / 2)) := by
  exact ClusterCuts.pair_selected_critical c critical C c_pos above root a b strong nonneg threshold bounded tie output valid

theorem constant_quotient_iff {K m : ℕ} (hK : 0 < K) (hm : 0 < m)
    (w : Vertex K m → Vertex K m → ℝ) (k : ℝ) (hw : ∀ u v, 0 ≤ w u v)
    (inside : ∀ i : Fin K, Robust w k (block m i))
    (output : Finset (Finset (Vertex K m)))
    (run : RefinesByMinCut w (fun _ => k) univ output) :
    output = plantedPartition K m ↔ ∀ S : Finset (Fin K), 2 ≤ S.card →
      ∃ A, ProperSide S A ∧ cutWeight (interWeight w) S A ≤ k := by
  exact ClusterCuts.constant_quotient_iff hK hm w k hw inside output run

theorem quotient_recovery_iff {K m : ℕ} (hK : 2 ≤ K) (hm : 0 < m)
    (w : Vertex K m → Vertex K m → ℝ) (threshold : ℕ → ℝ)
    (b : Fin K → Fin K → ℝ) (c : ℝ)
    (hw : ∀ u v, 0 ≤ w u v) (hb : ∀ i j, 0 ≤ b i j)
    (inside : ∀ i : Fin K, ∀ n : ℕ, 1 ≤ n → n ≤ K →
      Robust w (threshold (n*m)) (block m i))
    (agrees : ∀ S A : Finset (Fin K), ProperSide S A →
      (cutWeight (interWeight w) S A ≤ threshold (S.card*m) ↔ cutWeight b S A < c))
    (output : Finset (Finset (Vertex K m))) (run : RefinesByMinCut w threshold univ output) :
    output = plantedPartition K m ↔ quotientEligible b c := by
  exact ClusterCuts.quotient_recovery_iff hK hm w threshold b c hw hb inside agrees output run

theorem quotient_run_iff {K m : ℕ} (hK : 2 ≤ K) (hm : 0 < m)
    (w : Vertex K m → Vertex K m → ℝ) (threshold : ℕ → ℝ)
    (b : Fin K → Fin K → ℝ) (c : ℝ)
    (hw : ∀ u v, 0 ≤ w u v) (hb : ∀ i j, 0 ≤ b i j)
    (inside : ∀ i : Fin K, ∀ n : ℕ, 1 ≤ n → n ≤ K →
      Robust w (threshold (n*m)) (block m i))
    (agrees : ∀ S A : Finset (Fin K), ProperSide S A →
      (cutWeight (interWeight w) S A ≤ threshold (S.card*m) ↔ cutWeight b S A < c)) :
    RefinesByMinCut w threshold univ (plantedPartition K m) ↔ quotientEligible b c := by
  exact ClusterCuts.quotient_run_iff hK hm w threshold b c hw hb inside agrees

theorem singleton_output_iff {V : Type*} [DecidableEq V] (w : V → V → ℝ)
    (threshold : ℕ → ℝ)
    (hereditary : ∀ S A T, ProperSide S A → cutWeight w S A ≤ threshold S.card →
      T ⊆ S → ProperSide T (T ∩ A) → cutWeight w T (T ∩ A) ≤ threshold T.card)
    (S : Finset V) (P : Finset (Finset V)) (hne : S.Nonempty)
    (run : RefinesByMinCut w threshold S P) :
    P = S.image (fun i => ({i} : Finset V)) ↔
      ∀ T ⊆ S, 2 ≤ T.card → ∃ A, ProperSide T A ∧ cutWeight w T A ≤ threshold T.card := by
  exact ClusterCuts.singleton_output_iff w threshold hereditary S P hne run

theorem constant_singleton_output_iff {V : Type*} [DecidableEq V] (w : V → V → ℝ)
    (hw : ∀ u v, 0 ≤ w u v) (k : ℝ)
    (S : Finset V) (P : Finset (Finset V)) (hne : S.Nonempty)
    (run : RefinesByMinCut w (fun _ => k) S P) :
    P = S.image (fun i => ({i} : Finset V)) ↔
      ∀ T ⊆ S, 2 ≤ T.card → ∃ A, ProperSide T A ∧ cutWeight w T A ≤ k := by
  exact ClusterCuts.constant_singleton_output_iff w hw k S P hne run

theorem cutWeight_family {I V : Type*} [DecidableEq I] [DecidableEq V] (B : I → Finset V)
    (disj : Pairwise (fun i j => Disjoint (B i) (B j))) (w : V → V → ℝ) (S A : Finset I) :
    cutWeight w (S.biUnion B) (A.biUnion B) = cutWeight (betweenBlocks B w) S A := by
  exact ClusterCuts.cutWeight_family B disj w S A

theorem family_run_equivalence {I V : Type*} [DecidableEq I] [DecidableEq V] (B : I → Finset V)
    (hne : ∀ i, (B i).Nonempty) (disj : Pairwise (fun i j => Disjoint (B i) (B j)))
    (w : V → V → ℝ) (threshold : ℕ → ℝ) (hw : ∀ x y, 0 ≤ w x y)
    (S : Finset I)
    (inside : ∀ T ⊆ S, ∀ i ∈ T, Robust w (blockThreshold B threshold T) (B i))
    (output : Finset (Finset V)) :
    RefinesByMinCut w threshold (S.biUnion B) output ↔
      ∃ P, QuotientRun (betweenBlocks B w) (blockThreshold B threshold) S P ∧
        output = P.image (fun T => T.biUnion B) := by
  exact ClusterCuts.family_run_equivalence B hne disj w threshold hw S inside output

theorem constant_family_iff {I V : Type*} [DecidableEq I] [DecidableEq V] (B : I → Finset V)
    (hne : ∀ i, (B i).Nonempty) (disj : Pairwise (fun i j => Disjoint (B i) (B j)))
    (w : V → V → ℝ) (k : ℝ) (hw : ∀ x y, 0 ≤ w x y)
    (S : Finset I) (hs : S.Nonempty) (inside : ∀ i ∈ S, Robust w k (B i))
    (output : Finset (Finset V))
    (run : RefinesByMinCut w (fun _ => k) (S.biUnion B) output) :
    output = S.image B ↔ ∀ T ⊆ S, 2 ≤ T.card →
      ∃ A, ProperSide T A ∧ cutWeight (betweenBlocks B w) T A ≤ k := by
  exact ClusterCuts.constant_family_iff B hne disj w k hw S hs inside output run

theorem star_leaf_run (i : Fin 10) (hi : i ≠ 0) :
    RefinesByMinCut starWeight decimalThreshold univ {{i}, univ \ {i}} := by
  exact ClusterCuts.star_leaf_run i hi

theorem decimal_threshold_tie :
    ∃ P Q : Finset (Finset (Fin 10)), P ≠ Q ∧
      RefinesByMinCut starWeight decimalThreshold univ P ∧
      RefinesByMinCut starWeight decimalThreshold univ Q := by
  exact ClusterCuts.decimal_threshold_tie

theorem selected_sbm_phase {K : ℕ} (enough : 2 ≤ K)
    (c critical C : ℝ) (c_pos : 0 < c) (above : c < critical)
    (root : degreeRate c critical = 1) (a : Fin K → ℝ) (b : Fin K → Fin K → ℝ)
    (strong : ∀ i, critical ≤ a i) (symm : ∀ i j, b i j = b j i)
    (nonneg : ∀ i j, 0 ≤ b i j)
    (away : ∀ S A : Finset (Fin K), ProperSide S A → cutWeight b S A ≠ c)
    (threshold : ℕ → ℝ)
    (bounded : ∀ᶠ m in atTop, |threshold m - c * Real.log (m : ℝ)| ≤ C)
    (out : (m : ℕ) → Finset (Vertex K m × Vertex K m) → Finset (Finset (Vertex K m)))
    (valid : ∀ m G, RefinesByMinCut (weightGraph G) threshold univ (out m G)) :
    Tendsto (fun m => chance (allEdges K m) (blockChance a b)
      (fun G => out m G = plantedPartition K m)) atTop
      (nhds (if quotientEligible b c then 1 else 0)) := by
  exact ClusterCuts.selected_sbm_phase enough c critical C c_pos above root a b strong symm nonneg away threshold bounded out valid

theorem weak_block_failure {K : ℕ}
    (c critical C : ℝ) (c_pos : 0 < c) (above : c < critical)
    (root : degreeRate c critical = 1) (a : Fin K → ℝ) (b : Fin K → Fin K → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i j, 0 ≤ b i j)
    (i : Fin K) (pos : 0 < a i) (weak : a i < critical)
    (threshold : ℕ → ℝ)
    (bounded : ∀ᶠ m in atTop, |threshold m - c * Real.log (m : ℝ)| ≤ C) :
    Tendsto (fun m => blockProbability m a b threshold) atTop (nhds 0) := by
  exact ClusterCuts.weak_block_failure c critical C c_pos above root a b ha hb i pos weak threshold bounded

theorem cc_block_phase {K : ℕ} (hK : 0 < K) (a : Fin K → ℝ) (b : Fin K → Fin K → ℝ)
    (ha : ∀ i, 1 < a i) (hb : ∀ i j, 0 ≤ b i j) :
    Tendsto (fun m => blockProbability m a b (fun _ => 0)) atTop
      (nhds (if ∀ i j, i < j → b i j = 0 then 1 else 0)) := by
  exact ClusterCuts.cc_block_phase hK a b ha hb

theorem er_rounded (c critical C : ℝ) (k : ℕ → ℝ)
    (c_pos : 0 < c) (above : c < critical) (root : degreeRate c critical = 1)
    (bounded : ∀ᶠ m in atTop, |k m - (c * Real.log (m : ℝ) +
      (1 / (2 * Real.log (critical / c))) * Real.log (Real.log (m : ℝ)))| ≤ C) :
    Tendsto (fun m => erProbability m critical (k m) -
      Real.exp (-((m:ℝ) * binTail (m-1) (critical * Real.log (m:ℝ) / m) (k m))))
      atTop (nhds 0) := by
  exact ClusterCuts.er_rounded c critical C k c_pos above root bounded

theorem sbm_quotient_phase {K : ℕ} (enough : 2 ≤ K)
    (c critical C : ℝ) (c_pos : 0 < c) (above : c < critical)
    (root : degreeRate c critical = 1) (a : Fin K → ℝ) (b : Fin K → Fin K → ℝ)
    (strong : ∀ i, critical ≤ a i) (symm : ∀ i j, b i j = b j i)
    (nonneg : ∀ i j, 0 ≤ b i j)
    (away : ∀ S A : Finset (Fin K), ProperSide S A → cutWeight b S A ≠ c)
    (threshold : ℕ → ℝ)
    (bounded : ∀ᶠ m in atTop, |threshold m - c * Real.log (m : ℝ)| ≤ C) :
    Tendsto (fun m => blockProbability m a b threshold) atTop
      (nhds (if quotientEligible b c then 1 else 0)) := by
  exact ClusterCuts.sbm_quotient_phase enough c critical C c_pos above root a b strong symm nonneg away threshold bounded

theorem rounded_tail (a c beta : ℝ) (hc : 0 < c) (ha : c < a)
    (root : degreeRate c a = 1) (hbeta : beta * log (a/c) = 1/2)
    (k : ℕ → ℕ) (h : ∃ C, ∀ᶠ m : ℕ in atTop, |(k m:ℝ) - (c*log m + beta*log (log m))| ≤ C) :
    Tendsto (fun m : ℕ => (m:ℝ) * binTail (m-1) (a * log m / m) (k m) /
      (a/c)^((k m:ℝ) - c*log m - beta*log (log m))) atTop
        (𝓝 (a/(a-c) / √(2*π*c))) := by
  exact ClusterCuts.rounded_tail a c beta hc ha root hbeta k h

theorem bin_tail_identity (n k : ℕ) (p : ℝ) (hk : k ≤ n) :
    ((n : ℝ) * p - k) * binTail n p k + ∑ i ∈ range k, binTail n p i =
      ((n : ℝ) - k) * p * binMass n p k := by
  exact ClusterCuts.bin_tail_identity n k p hk

theorem bin_tail_ratio_bounds (n k : ℕ) (p r : ℝ)
    (hk : k < n) (hp : 0 < p) (hp1 : p < 1) (hr : 0 < r) (hr1 : r < 1)
    (ratio : (k : ℝ) ≤ r * (((n : ℝ) - k) * p)) (hgap : 0 < (n : ℝ) * p - k) :
    (((n : ℝ) - k) * p) / (n * p - k + 1 / (1-r)) ≤ binTail n p k / binMass n p k ∧
    binTail n p k / binMass n p k ≤ (((n : ℝ) - k) * p) / (n * p - k) := by
  exact ClusterCuts.bin_tail_ratio_bounds n k p r hk hp hp1 hr hr1 ratio hgap

theorem bin_tail_ratio_of_size (a c : ℝ) (hc : 0 < c) (hca : c < a)
    (n k : ℕ → ℕ) (hn : Tendsto (fun m : ℕ => (n m : ℝ) / m) atTop (𝓝 1))
    (hk : Tendsto (fun m : ℕ => (k m : ℝ) / log m) atTop (𝓝 c)) :
    Tendsto (fun m : ℕ => binTail (n m) (a * log m / m) (k m) /
      binMass (n m) (a * log m / m) (k m)) atTop (𝓝 (a / (a-c))) := by
  exact ClusterCuts.bin_tail_ratio_of_size a c hc hca n k hn hk

theorem bin_tail_ratio (a c : ℝ) (hc : 0 < c) (hca : c < a) (k : ℕ → ℕ)
    (hk : Tendsto (fun m : ℕ => (k m : ℝ) / log m) atTop (𝓝 c)) :
    Tendsto (fun m : ℕ => binTail (m-1) (a * log m / m) (k m) /
      binMass (m-1) (a * log m / m) (k m)) atTop (𝓝 (a / (a-c))) := by
  exact ClusterCuts.bin_tail_ratio a c hc hca k hk

theorem degree_window_upper (n : ℕ → ℕ) (t : ℕ → ℝ) (c critical beta : ℝ)
    (hc : 0 < c) (hcrit : c < critical) (rate : degreeRate c critical = 1)
    (size : ∃ C : ℝ, ∀ᶠ m in atTop, |(n m : ℝ) - (m : ℝ)| ≤ C)
    (thresh : ∃ C : ℝ, ∀ᶠ m in atTop,
      |t m - (c * Real.log (m : ℝ) + beta * Real.log (Real.log (m : ℝ)))| ≤ C)
    (regime : beta < 1 / (2 * Real.log (critical / c))) :
    Tendsto (fun m : ℕ => (m : ℝ) * binTail (n m) (critical * Real.log (m : ℝ) / m) (t m))
      atTop (nhds 0) := by
  exact ClusterCuts.degree_window_upper n t c critical beta hc hcrit rate size thresh regime

theorem degree_window_lower (n : ℕ → ℕ) (t : ℕ → ℝ) (c critical beta : ℝ)
    (hc : 0 < c) (hcrit : c < critical) (rate : degreeRate c critical = 1)
    (size : ∃ C : ℝ, ∀ᶠ m in atTop, |(n m : ℝ) - (m : ℝ)| ≤ C)
    (thresh : ∃ C : ℝ, ∀ᶠ m in atTop,
      |t m - (c * Real.log (m : ℝ) + beta * Real.log (Real.log (m : ℝ)))| ≤ C)
    (regime : 1 / (2 * Real.log (critical / c)) < beta) :
    Tendsto (fun m : ℕ => (m : ℝ) * binTail (n m) (critical * Real.log (m : ℝ) / m) (t m))
      atTop atTop := by
  exact ClusterCuts.degree_window_lower n t c critical beta hc hcrit rate size thresh regime

theorem degree_window_boundary (n : ℕ → ℕ) (t : ℕ → ℝ) (c critical beta : ℝ)
    (hc : 0 < c) (hcrit : c < critical) (rate : degreeRate c critical = 1)
    (size : ∃ C : ℝ, ∀ᶠ m in atTop, |(n m : ℝ) - (m : ℝ)| ≤ C)
    (thresh : ∃ C : ℝ, ∀ᶠ m in atTop,
      |t m - (c * Real.log (m : ℝ) + beta * Real.log (Real.log (m : ℝ)))| ≤ C)
    (regime : beta = 1 / (2 * Real.log (critical / c))) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᶠ m : ℕ in atTop,
      (m : ℝ) * binTail (n m) (critical * Real.log (m : ℝ) / m) (t m) ∈ Set.Icc A B := by
  exact ClusterCuts.degree_window_boundary n t c critical beta hc hcrit rate size thresh regime

end ClusterCutsChallenge
