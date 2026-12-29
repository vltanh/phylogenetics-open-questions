module

public import TraceCut.GridDefs

@[expose] public section
namespace TraceCutChallenge

open Finset TraceCut

section

theorem structural_certificate (n : ℕ) :
    PairwiseCompatible n ∧
    (∀ v : Vertex n, (neighbors v).card ≤ 2) ∧
    (∀ e : Edge n, (neighbors (endpoints e).1).card = 1) := by
  sorry

theorem score_upper_bound {n : ℕ} (p : Fin n → ℕ) (a b : ℕ)
    (A : Alignment n) : score p a b A ≤ optimumFormula p a b := by
  sorry

theorem greedy_score {n : ℕ} (p : Fin n → ℕ) (a b : ℕ) :
    score p a b (greedyAlignment n) = a + b := by
  sorry

theorem left_witness_score {n : ℕ} (p : Fin n → ℕ) (a b : ℕ) :
    score p a b (leftWitness n) = total p + a := by
  sorry

theorem right_witness_score {n : ℕ} (p : Fin n → ℕ) (a b : ℕ) :
    score p a b (rightWitness n) = total p + b := by
  sorry

theorem optimum_exact {n : ℕ} (p : Fin n → ℕ) (a b : ℕ) :
    IsGreatest {m : ℕ | ∃ A : Alignment n, score p a b A = m}
      (optimumFormula p a b) := by
  sorry

theorem immediate_component_graph_empty {n : ℕ} (i : Fin n)
    (c d : Component) : ¬ ComponentArc ImmediatelyBefore i c d := by
  sorry

theorem full_order_left_to_anchors {n : ℕ} (i : Fin n) :
    ComponentArc Before i .left .anchors := by
  sorry

theorem full_order_anchors_to_left {n : ℕ} (i : Fin n) :
    ComponentArc Before i .anchors .left := by
  sorry

theorem cut_left {n : ℕ} (p : Fin n → ℕ) (a b : ℕ) (i : Fin n) :
    frontCut p a b i .left = p i := by
  sorry

theorem cut_right {n : ℕ} (p : Fin n → ℕ) (a b : ℕ) (i : Fin n) :
    frontCut p a b i .right = b := by
  sorry

theorem cut_bridge {n : ℕ} (p : Fin n → ℕ) (a b : ℕ) (i : Fin n) :
    frontCut p a b i .bridge = a + b := by
  sorry

theorem cut_rightBridge {n : ℕ} (p : Fin n → ℕ) (a b : ℕ) (i : Fin n) :
    frontCut p a b i .rightBridge = a := by
  sorry

theorem minimum_column_unique {n : ℕ} (p : Fin n → ℕ) (a b : ℕ)
    (i : Fin n) (ha : p i < a) (hb : p i < b) (c : FrontChoice) :
    MinimumColumn p a b i c ↔ c = .left := by
  sorry

theorem choose_column_is_minimum {n : ℕ} (p : Fin n → ℕ) (a b : ℕ) (i : Fin n) :
    MinimumColumn p a b i (chooseColumn (p i) a b) := by
  sorry

theorem burn_prefix_all_left (a b : ℕ) (ps : List ℕ)
    (h : ∀ p ∈ ps, p < a ∧ p < b) :
    burnPrefix a b ps = List.replicate ps.length FrontChoice.left := by
  sorry

theorem anchor_minimum_unique (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (c : AnchorChoice) : MinimumAnchor a b c ↔ c = .all := by
  sorry

theorem greedy_certificate {n : ℕ} (p : Fin n → ℕ) (a b : ℕ)
    (h : SmallGoods p a b) :
    (∀ (i : Fin n) c d, ¬ ComponentArc ImmediatelyBefore i c d) ∧
    (∀ i : Fin n, ComponentArc Before i .left .anchors ∧ ComponentArc Before i .anchors .left) ∧
    (∀ (i : Fin n) c, MinimumColumn p a b i c ↔ c = .left) ∧
    score p a b (greedyAlignment n) = a + b := by
  sorry

theorem unit_total (n : ℕ) : total (fun _ : Fin n => 1) = n := by
  sorry

theorem unit_optimum (n : ℕ) :
    optimumFormula (fun _ : Fin n => 1) 2 2 = max 4 (n + 2) := by
  sorry

theorem unit_greedy_score (n : ℕ) :
    score (fun _ : Fin n => 1) 2 2 (greedyAlignment n) = 4 := by
  sorry

theorem no_constant_factor (K : ℕ) :
    K * score (fun _ : Fin (4 * K + 1) => 1) 2 2 (greedyAlignment (4 * K + 1)) <
      optimumFormula (fun _ : Fin (4 * K + 1) => 1) 2 2 := by
  sorry

theorem unit_goods_small (n : ℕ) : SmallGoods (fun _ : Fin n => 1) 2 2 := by
  sorry

theorem forward_reverse_scores {n : ℕ} (p : Fin n → ℕ) (a b : ℕ) :
    max (score p a b (greedyAlignment n))
      (score (fun i => p i.rev) b a (greedyAlignment n)) = a + b := by
  sorry

theorem no_constant_factor_bidirectional (K : ℕ) :
    K * max
      (score (fun _ : Fin (4 * K + 1) => 1) 2 2 (greedyAlignment (4 * K + 1)))
      (score (fun _ : Fin (4 * K + 1) => 1) 2 2 (greedyAlignment (4 * K + 1))) <
      optimumFormula (fun _ : Fin (4 * K + 1) => 1) 2 2 := by
  sorry

theorem reversed_weights_small {n : ℕ} (p : Fin n → ℕ) (a b : ℕ)
    (h : SmallGoods p a b) : SmallGoods (fun i => p i.rev) b a := by
  sorry

theorem canonical_step {n : ℕ} (l r : Fin n) :
    TakesFirst (greedyAlignment n) l r .left := by
  sorry

theorem canonical_walk {n : ℕ} {p : Fin n → ℕ} {a b : ℕ}
    (h : SmallGoods p a b) (l r : Fin n) : CutWalk p a b (greedyAlignment n) l r := by
  sorry

theorem walk_separates {n : ℕ} {p : Fin n → ℕ} {a b : ℕ} {A : Alignment n}
    {l r : Fin n} (h : SmallGoods p a b) (w : CutWalk p a b A l r)
    (k : Fin n) (lt : l ≤ k) (gt : k ≤ r) : A.leftRank k < A.rightRank k := by
  sorry

theorem walk_bound {n : ℕ} {p : Fin n → ℕ} {a b : ℕ} {A : Alignment n}
    (h : SmallGoods p a b) (w : CutWindows p a b A) : score p a b A ≤ a + b := by
  sorry

theorem adaptive_anchor_cost {n : ℕ} (p : Fin n → ℕ) (a b : ℕ) (h : SmallGoods p a b) :
    IsGreatest {r | ∃ A : Alignment n, CutWindows p a b A ∧ score p a b A = r}
      (a+b) := by
  sorry

theorem adaptive_anchor_gap (K : ℕ) (A : Alignment (4*K+1))
    (h : CutWindows (fun _ => 1) 2 2 A) :
    K * score (fun _ => 1) 2 2 A < optimumFormula (fun _ : Fin (4*K+1) => 1) 2 2 := by
  sorry

theorem horizon_candidate {n : ℕ} (B d : ℕ) (l r : Fin n) (live : l.val+d ≤ r.val+1) :
    ∃ f : Fin d → Fin n, (∀ k, (f k).val = l.val+k.val ∧ f k ≤ r ∧
      TakesFirst (greedyAlignment n) (f k) r .left) ∧
      ∑ k, frontCut (fun _ => 1) (B+1) (B+1) (f k) .left = d := by
  sorry

theorem horizon_bound {n H B : ℕ} {A : Alignment n} {l r : Fin n} (pos : 0 < H)
    (run : HorizonWalk H B A l r) (li : l ≤ r) (g : InWindow A l r) :
    goodsScore (fun _ => 1) A ≤ H := by
  sorry

theorem horizon_run {n : ℕ} (H B : ℕ) (hb : 0 < B) (l r : Fin n) :
    HorizonWalk H B (greedyAlignment n) l r := by
  sorry

theorem horizon_cost {n : ℕ} (hn : 0 < n) (H B : ℕ) (pos : 0 < H) (low : H ≤ B) :
    IsGreatest {r | ∃ A : Alignment n, HorizonPolicy H B A ∧
      score (fun _ => 1) (B+1) (B+1) A = r} (2*(B+1)) := by
  sorry

theorem horizon_gap (K H B : ℕ) (pos : 0 < H) (low : H ≤ B)
    (A : Alignment (K*(2*(B+1))+1)) (h : HorizonPolicy H B A) :
    K * score (fun _ => 1) (B+1) (B+1) A <
      optimumFormula (fun _ : Fin (K*(2*(B+1))+1) => 1) (B+1) (B+1) := by
  sorry

theorem grid_pairwise (n : ℕ) : GridCompatible n := by
  sorry

theorem grid_reverse {n : ℕ} (u v : Cell n) :
    turnCell (turnCell u) = u ∧
    (gridNext (turnCell v) (turnCell u) ↔ gridNext u v) ∧
    (gridAdj (turnCell u) (turnCell v) ↔ gridAdj u v) ∧
    ((∃ i j, u = .a i ∧ v = .b j) ↔
      (∃ i j, turnCell v = .a i ∧ turnCell u = .b j)) := by
  sorry

theorem grid_pair_bound {n : ℕ} {T : Ranks n} (h : GridOrdered T) (i j : Fin n) :
    2 * gridCross T i j + (gridL T i + gridR T j) ≤ 4 := by
  sorry

theorem grid_totals {n : ℕ} {T : Ranks n} (h : GridOrdered T) :
    2 * gridCount T + n * gridStars T ≤ 4 * n * n ∧ gridCount T ≤ n * n := by
  sorry

theorem schedule_scores (n p w : ℕ) :
    GridOrdered (gridSchedule n) ∧ gridScore p w (gridSchedule n) = 4*n*w := by
  sorry

theorem alternative_scores (n p w : ℕ) :
    GridOrdered (gridAlternative n) ∧
      gridScore p w (gridAlternative n) = n * (n*p + 2*w) := by
  sorry

theorem grid_optimal {n : ℕ} (hn : 0 < n) (p w : ℕ) :
    IsGreatest {r : ℕ | ∃ T : Ranks n, GridOrdered T ∧ gridScore p w T = r}
      (gridOpt n p w) := by
  sorry

theorem lead_unreachable {n : ℕ} {T : Ranks n} {t : ℕ} (ext : Bool)
    (early : ∀ v, Guard v → t ≤ T v) (i : Fin n) (u : Cell n)
    (h : GridReach ext T t u (.a i)) : u = .a i := by
  sorry

theorem grid_sources {n : ℕ} {T : Ranks n} {t : ℕ} (ext : Bool)
    (early : ∀ v, Guard v → t ≤ T v) (i : Fin n) (live : t ≤ T (.a i))
    (u : Cell n) : GridSource ext T t u ↔ startCell u ∧ t ≤ T u := by
  sorry

theorem forced_prefix {n : ℕ} {T : Ranks n} (ext : Bool) (src : GridSourced ext T)
    (i : Fin n) (v : Cell n) (h : ¬startCell v) : T (.a i) < T v := by
  sorry

theorem forced_score {n : ℕ} (ext : Bool) (p w : ℕ) (T : Ranks n)
    (src : GridSourced ext T) : gridScore p w T ≤ 4*n*w := by
  sorry

theorem grid_attain (n : ℕ) (ext : Bool) : GridCertificate ext (gridSchedule n) := by
  sorry

theorem grid_cost (n p w : ℕ) (ext : Bool) :
    IsGreatest {r : ℕ | ∃ T : Ranks n, GridSourced ext T ∧ gridScore p w T = r} (4*n*w) ∧
    IsGreatest {r : ℕ | ∃ T : Ranks n, GridCertificate ext T ∧ gridScore p w T = r}
      (4*n*w) := by
  sorry

theorem guard_barrier {n : ℕ} {T : Ranks n} (h : GridFlexible T)
    (i j : Fin n) (t : ℕ) (a : t ≤ T (.a i)) (b : t ≤ T (.b j)) :
    ∀ u, Guard u → t ≤ T u := by
  sorry

theorem adaptive_separation {n : ℕ} {T : Ranks n} (h : GridFlexible T)
    (i j : Fin n) : T (.a i) ≠ T (.b j) := by
  sorry

theorem adaptive_cost (n p w : ℕ) :
    IsGreatest {r : ℕ | ∃ T : Ranks n, GridFlexible T ∧ gridScore p w T = r}
      (4*n*w) := by
  sorry

theorem unity_gap (K : ℕ) :
    let n := 4*K+1
    ∀ T : Ranks n, GridFlexible T → K * gridScore 1 1 T < gridOpt n 1 1 := by
  sorry

theorem fixed_size_gap (K : ℕ) (T : Ranks 1) (h : GridFlexible T) :
    K * gridScore (4*K+1) 1 T < gridOpt 1 (4*K+1) 1 := by
  sorry

end

end TraceCutChallenge
