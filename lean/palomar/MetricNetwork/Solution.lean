module
public import MetricNetwork.Main
public noncomputable section
namespace MetricNetworkChallenge
open MetricNetwork Filter Topology
open scoped BigOperators

theorem unchangedGraphReduction {n : ℕ} (g : G n) (hc : threeConnected g)
    (hn : ∃ u t, u≠t ∧ ¬ g.Adj u t) :
    ∃ d : Digraph n, network d ∧ nsinks d=2 ∧ under d=g ∧
      (ordinary g (fun _ _ => 1) ↔ ordinary (under d) (fun _ _ => 1)) := by
  apply MetricNetwork.unchangedGraphReduction <;> assumption

theorem polynomialConstraints {n : ℕ} (g : G n) (w : W n) (hw : lengths g w) (p : Fin n → Pt) :
    fits g w p ↔ algebraic g w p := by
  apply MetricNetwork.polynomialConstraints <;> assumption

theorem upwardPolynomialConstraints {n : ℕ} (d : Digraph n) (w : W n) (hw : lengths (under d) w) :
    upward d w ↔ ∃ p, algebraic (under d) w p ∧ ∀ a b, d a b → (p a).2<(p b).2 := by
  apply MetricNetwork.upwardPolynomialConstraints <;> assumption

theorem treeLengths {n : ℕ} (d : Digraph n) (hd : network d) (ht : (under d).IsTree)
    (w : W n) (hw : lengths (under d) w) : upward d w := by
  apply MetricNetwork.treeLengths <;> assumption

theorem oneCycle {n k : ℕ} (g : G n) (h : g.Connected) (he : (edges g).card=n)
    (f : Fin k → Fin n) (hf : cycle g f) (w : W n) (hw : lengths g w) :
    ordinary g w ↔ ∀ i, 2*w (f i) (f (next i)) < ∑ j, w (f j) (f (next j)) := by
  apply MetricNetwork.oneCycle <;> assumption

theorem trianglePacking {n r : ℕ} (g : G n) (h : g.Connected) (a : Fin r → Fin 3 → Fin n)
    (ha : triangles g r a) (v : Fin n) (D : ℕ) (hd : ∀ i j, g.dist v (a i j) ≤ D)
    (hf : ordinary g (fun _ _ => 1)) : (r:ℝ)*Real.sqrt 3/4 ≤ Real.pi*(D:ℝ)^2 := by
  apply MetricNetwork.trianglePacking <;> assumption

theorem binaryCactusFailure : ∃ n (d : Digraph n), network d ∧ binary d ∧ treeChild d ∧
    triangleCactus (under d) ∧ ¬ ordinary (under d) (fun _ _ => 1) := by
  apply MetricNetwork.binaryCactusFailure <;> assumption

theorem upwardDifference : ∃ n (d : Digraph n), network d ∧ binary d ∧
    (edges (under d)).card=n ∧ ordinary (under d) (fun _ _ => 1) ∧
    ¬ upward d (fun _ _ => 1) := by
  apply MetricNetwork.upwardDifference <;> assumption
end MetricNetworkChallenge
