module

public import TraceCut

@[expose] public section
namespace TraceCutChallenge

open Finset TraceCut

section

theorem structural_certificate (n : ℕ) :
    PairwiseCompatible n ∧
    (∀ v : Vertex n, (neighbors v).card ≤ 2) ∧
    (∀ e : Edge n, (neighbors (endpoints e).1).card = 1) := by
  exact TraceCut.structural_certificate n

theorem score_upper_bound {n : ℕ} (p : Fin n → ℕ) (a b : ℕ)
    (A : Alignment n) : score p a b A ≤ optimumFormula p a b := by
  exact TraceCut.score_upper_bound p a b A

theorem greedy_score {n : ℕ} (p : Fin n → ℕ) (a b : ℕ) :
    score p a b (greedyAlignment n) = a + b := by
  exact TraceCut.greedy_score p a b

theorem left_witness_score {n : ℕ} (p : Fin n → ℕ) (a b : ℕ) :
    score p a b (leftWitness n) = total p + a := by
  exact TraceCut.left_witness_score p a b

theorem right_witness_score {n : ℕ} (p : Fin n → ℕ) (a b : ℕ) :
    score p a b (rightWitness n) = total p + b := by
  exact TraceCut.right_witness_score p a b

theorem optimum_exact {n : ℕ} (p : Fin n → ℕ) (a b : ℕ) :
    IsGreatest {m : ℕ | ∃ A : Alignment n, score p a b A = m}
      (optimumFormula p a b) := by
  exact TraceCut.optimum_exact p a b

theorem immediate_component_graph_empty {n : ℕ} (i : Fin n)
    (c d : Component) : ¬ ComponentArc ImmediatelyBefore i c d := by
  exact TraceCut.immediate_component_graph_empty i c d

theorem full_order_left_to_anchors {n : ℕ} (i : Fin n) :
    ComponentArc Before i .left .anchors := by
  exact TraceCut.full_order_left_to_anchors i

theorem full_order_anchors_to_left {n : ℕ} (i : Fin n) :
    ComponentArc Before i .anchors .left := by
  exact TraceCut.full_order_anchors_to_left i

theorem cut_left {n : ℕ} (p : Fin n → ℕ) (a b : ℕ) (i : Fin n) :
    frontCut p a b i .left = p i := by
  exact TraceCut.cut_left p a b i

theorem cut_right {n : ℕ} (p : Fin n → ℕ) (a b : ℕ) (i : Fin n) :
    frontCut p a b i .right = b := by
  exact TraceCut.cut_right p a b i

theorem cut_bridge {n : ℕ} (p : Fin n → ℕ) (a b : ℕ) (i : Fin n) :
    frontCut p a b i .bridge = a + b := by
  exact TraceCut.cut_bridge p a b i

theorem cut_rightBridge {n : ℕ} (p : Fin n → ℕ) (a b : ℕ) (i : Fin n) :
    frontCut p a b i .rightBridge = a := by
  exact TraceCut.cut_rightBridge p a b i

theorem minimum_column_unique {n : ℕ} (p : Fin n → ℕ) (a b : ℕ)
    (i : Fin n) (ha : p i < a) (hb : p i < b) (c : FrontChoice) :
    MinimumColumn p a b i c ↔ c = .left := by
  exact TraceCut.minimum_column_unique p a b i ha hb c

theorem choose_column_is_minimum {n : ℕ} (p : Fin n → ℕ) (a b : ℕ) (i : Fin n) :
    MinimumColumn p a b i (chooseColumn (p i) a b) := by
  exact TraceCut.choose_column_is_minimum p a b i

theorem burn_prefix_all_left (a b : ℕ) (ps : List ℕ)
    (h : ∀ p ∈ ps, p < a ∧ p < b) :
    burnPrefix a b ps = List.replicate ps.length FrontChoice.left := by
  exact TraceCut.burn_prefix_all_left a b ps h

theorem anchor_minimum_unique (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (c : AnchorChoice) : MinimumAnchor a b c ↔ c = .all := by
  exact TraceCut.anchor_minimum_unique a b ha hb c

theorem greedy_certificate {n : ℕ} (p : Fin n → ℕ) (a b : ℕ)
    (h : SmallGoods p a b) :
    (∀ (i : Fin n) c d, ¬ ComponentArc ImmediatelyBefore i c d) ∧
    (∀ i : Fin n, ComponentArc Before i .left .anchors ∧ ComponentArc Before i .anchors .left) ∧
    (∀ (i : Fin n) c, MinimumColumn p a b i c ↔ c = .left) ∧
    score p a b (greedyAlignment n) = a + b := by
  exact TraceCut.greedy_certificate p a b h

theorem unit_total (n : ℕ) : total (fun _ : Fin n => 1) = n := by
  exact TraceCut.unit_total n

theorem unit_optimum (n : ℕ) :
    optimumFormula (fun _ : Fin n => 1) 2 2 = max 4 (n + 2) := by
  exact TraceCut.unit_optimum n

theorem unit_greedy_score (n : ℕ) :
    score (fun _ : Fin n => 1) 2 2 (greedyAlignment n) = 4 := by
  exact TraceCut.unit_greedy_score n

theorem no_constant_factor (K : ℕ) :
    K * score (fun _ : Fin (4 * K + 1) => 1) 2 2 (greedyAlignment (4 * K + 1)) <
      optimumFormula (fun _ : Fin (4 * K + 1) => 1) 2 2 := by
  exact TraceCut.no_constant_factor K

theorem unit_goods_small (n : ℕ) : SmallGoods (fun _ : Fin n => 1) 2 2 := by
  exact TraceCut.unit_goods_small n

theorem forward_reverse_scores {n : ℕ} (p : Fin n → ℕ) (a b : ℕ) :
    max (score p a b (greedyAlignment n))
      (score (fun i => p i.rev) b a (greedyAlignment n)) = a + b := by
  exact TraceCut.forward_reverse_scores p a b

theorem no_constant_factor_bidirectional (K : ℕ) :
    K * max
      (score (fun _ : Fin (4 * K + 1) => 1) 2 2 (greedyAlignment (4 * K + 1)))
      (score (fun _ : Fin (4 * K + 1) => 1) 2 2 (greedyAlignment (4 * K + 1))) <
      optimumFormula (fun _ : Fin (4 * K + 1) => 1) 2 2 := by
  exact TraceCut.no_constant_factor_bidirectional K

theorem reversed_weights_small {n : ℕ} (p : Fin n → ℕ) (a b : ℕ)
    (h : SmallGoods p a b) : SmallGoods (fun i => p i.rev) b a := by
  exact TraceCut.reversed_weights_small p a b h

theorem canonical_step {n : ℕ} (l r : Fin n) :
    TakesFirst (greedyAlignment n) l r .left := by
  exact TraceCut.canonical_step l r

theorem canonical_walk {n : ℕ} {p : Fin n → ℕ} {a b : ℕ}
    (h : SmallGoods p a b) (l r : Fin n) : CutWalk p a b (greedyAlignment n) l r := by
  exact TraceCut.canonical_walk h l r

theorem walk_separates {n : ℕ} {p : Fin n → ℕ} {a b : ℕ} {A : Alignment n}
    {l r : Fin n} (h : SmallGoods p a b) (w : CutWalk p a b A l r)
    (k : Fin n) (lt : l ≤ k) (gt : k ≤ r) : A.leftRank k < A.rightRank k := by
  exact TraceCut.walk_separates h w k lt gt

theorem walk_bound {n : ℕ} {p : Fin n → ℕ} {a b : ℕ} {A : Alignment n}
    (h : SmallGoods p a b) (w : CutWindows p a b A) : score p a b A ≤ a + b := by
  exact TraceCut.walk_bound h w

theorem adaptive_anchor_cost {n : ℕ} (p : Fin n → ℕ) (a b : ℕ) (h : SmallGoods p a b) :
    IsGreatest {r | ∃ A : Alignment n, CutWindows p a b A ∧ score p a b A = r}
      (a+b) := by
  exact TraceCut.adaptive_anchor_cost p a b h

theorem adaptive_anchor_gap (K : ℕ) (A : Alignment (4*K+1))
    (h : CutWindows (fun _ => 1) 2 2 A) :
    K * score (fun _ => 1) 2 2 A < optimumFormula (fun _ : Fin (4*K+1) => 1) 2 2 := by
  exact TraceCut.adaptive_anchor_gap K A h

theorem horizon_candidate {n : ℕ} (B d : ℕ) (l r : Fin n) (live : l.val+d ≤ r.val+1) :
    ∃ f : Fin d → Fin n, (∀ k, (f k).val = l.val+k.val ∧ f k ≤ r ∧
      TakesFirst (greedyAlignment n) (f k) r .left) ∧
      ∑ k, frontCut (fun _ => 1) (B+1) (B+1) (f k) .left = d := by
  exact TraceCut.horizon_candidate B d l r live

theorem horizon_bound {n H B : ℕ} {A : Alignment n} {l r : Fin n} (pos : 0 < H)
    (run : HorizonWalk H B A l r) (li : l ≤ r) (g : InWindow A l r) :
    goodsScore (fun _ => 1) A ≤ H := by
  exact TraceCut.horizon_bound pos run li g

theorem horizon_run {n : ℕ} (H B : ℕ) (hb : 0 < B) (l r : Fin n) :
    HorizonWalk H B (greedyAlignment n) l r := by
  exact TraceCut.horizon_run H B hb l r

theorem horizon_cost {n : ℕ} (hn : 0 < n) (H B : ℕ) (pos : 0 < H) (low : H ≤ B) :
    IsGreatest {r | ∃ A : Alignment n, HorizonPolicy H B A ∧
      score (fun _ => 1) (B+1) (B+1) A = r} (2*(B+1)) := by
  exact TraceCut.horizon_cost hn H B pos low

theorem horizon_gap (K H B : ℕ) (pos : 0 < H) (low : H ≤ B)
    (A : Alignment (K*(2*(B+1))+1)) (h : HorizonPolicy H B A) :
    K * score (fun _ => 1) (B+1) (B+1) A <
      optimumFormula (fun _ : Fin (K*(2*(B+1))+1) => 1) (B+1) (B+1) := by
  exact TraceCut.horizon_gap K H B pos low A h

theorem grid_pairwise (n : ℕ) : GridCompatible n := by
  exact TraceCut.grid_pairwise n

theorem grid_reverse {n : ℕ} (u v : Cell n) :
    turnCell (turnCell u) = u ∧
    (gridNext (turnCell v) (turnCell u) ↔ gridNext u v) ∧
    (gridAdj (turnCell u) (turnCell v) ↔ gridAdj u v) ∧
    ((∃ i j, u = .a i ∧ v = .b j) ↔
      (∃ i j, turnCell v = .a i ∧ turnCell u = .b j)) := by
  exact TraceCut.grid_reverse u v

theorem grid_pair_bound {n : ℕ} {T : Ranks n} (h : GridOrdered T) (i j : Fin n) :
    2 * gridCross T i j + (gridL T i + gridR T j) ≤ 4 := by
  exact TraceCut.grid_pair_bound h i j

theorem grid_totals {n : ℕ} {T : Ranks n} (h : GridOrdered T) :
    2 * gridCount T + n * gridStars T ≤ 4 * n * n ∧ gridCount T ≤ n * n := by
  exact TraceCut.grid_totals h

theorem schedule_scores (n p w : ℕ) :
    GridOrdered (gridSchedule n) ∧ gridScore p w (gridSchedule n) = 4*n*w := by
  exact TraceCut.schedule_scores n p w

theorem alternative_scores (n p w : ℕ) :
    GridOrdered (gridAlternative n) ∧
      gridScore p w (gridAlternative n) = n * (n*p + 2*w) := by
  exact TraceCut.alternative_scores n p w

theorem grid_optimal {n : ℕ} (hn : 0 < n) (p w : ℕ) :
    IsGreatest {r : ℕ | ∃ T : Ranks n, GridOrdered T ∧ gridScore p w T = r}
      (gridOpt n p w) := by
  exact TraceCut.grid_optimal hn p w

theorem lead_unreachable {n : ℕ} {T : Ranks n} {t : ℕ} (ext : Bool)
    (early : ∀ v, Guard v → t ≤ T v) (i : Fin n) (u : Cell n)
    (h : GridReach ext T t u (.a i)) : u = .a i := by
  exact TraceCut.lead_unreachable ext early i u h

theorem grid_sources {n : ℕ} {T : Ranks n} {t : ℕ} (ext : Bool)
    (early : ∀ v, Guard v → t ≤ T v) (i : Fin n) (live : t ≤ T (.a i))
    (u : Cell n) : GridSource ext T t u ↔ startCell u ∧ t ≤ T u := by
  exact TraceCut.grid_sources ext early i live u

theorem forced_prefix {n : ℕ} {T : Ranks n} (ext : Bool) (src : GridSourced ext T)
    (i : Fin n) (v : Cell n) (h : ¬startCell v) : T (.a i) < T v := by
  exact TraceCut.forced_prefix ext src i v h

theorem forced_score {n : ℕ} (ext : Bool) (p w : ℕ) (T : Ranks n)
    (src : GridSourced ext T) : gridScore p w T ≤ 4*n*w := by
  exact TraceCut.forced_score ext p w T src

theorem grid_attain (n : ℕ) (ext : Bool) : GridCertificate ext (gridSchedule n) := by
  exact TraceCut.grid_attain n ext

theorem grid_cost (n p w : ℕ) (ext : Bool) :
    IsGreatest {r : ℕ | ∃ T : Ranks n, GridSourced ext T ∧ gridScore p w T = r} (4*n*w) ∧
    IsGreatest {r : ℕ | ∃ T : Ranks n, GridCertificate ext T ∧ gridScore p w T = r}
      (4*n*w) := by
  exact TraceCut.grid_cost n p w ext

theorem guard_barrier {n : ℕ} {T : Ranks n} (h : GridFlexible T)
    (i j : Fin n) (t : ℕ) (a : t ≤ T (.a i)) (b : t ≤ T (.b j)) :
    ∀ u, Guard u → t ≤ T u := by
  exact TraceCut.guard_barrier h i j t a b

theorem adaptive_separation {n : ℕ} {T : Ranks n} (h : GridFlexible T)
    (i j : Fin n) : T (.a i) ≠ T (.b j) := by
  exact TraceCut.adaptive_separation h i j

theorem adaptive_cost (n p w : ℕ) :
    IsGreatest {r : ℕ | ∃ T : Ranks n, GridFlexible T ∧ gridScore p w T = r}
      (4*n*w) := by
  exact TraceCut.adaptive_cost n p w

theorem unity_gap (K : ℕ) :
    let n := 4*K+1
    ∀ T : Ranks n, GridFlexible T → K * gridScore 1 1 T < gridOpt n 1 1 := by
  exact TraceCut.unity_gap K

theorem fixed_size_gap (K : ℕ) (T : Ranks 1) (h : GridFlexible T) :
    K * gridScore (4*K+1) 1 T < gridOpt 1 (4*K+1) 1 := by
  exact TraceCut.fixed_size_gap K T h

end

end TraceCutChallenge
