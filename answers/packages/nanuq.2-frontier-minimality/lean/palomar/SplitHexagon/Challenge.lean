module

public import SplitHexagon.Space
public import SplitHexagon.Patches
public import Nanuq.SplitsGraphs.Proposition30

@[expose] public section
namespace SplitHexagonChallenge
open SplitHexagon Nanuq External.DressHuson2004.CNA Finset

theorem outer_codes :
    ∀ t : Taxon, (outer t).val = outerNat t.val := by
  sorry

theorem base_edge_count :
    (edges 0).length = 12 ∧ (edges 1).length = 15 ∧
      (edges 2).length = 15 := by
  sorry

theorem frontier_count : boundary.length = 12 := by
  sorry

theorem frontier_color_multiplicities :
    ∀ c : Color, (boundary.filter (fun e => e.2.2 == c)).length =
      if c.val < 3 then 2 else 1 := by
  sorry

theorem no_outer_chords :
    ∀ i j : Taxon, i ≠ j → adjacentCorners i j = false →
      ∀ k : Mode, ∀ c : Color,
        hasColoredEdge k c (outer i) (outer j) = false := by
  sorry

theorem only_three_neighbor_centers :
    ∀ v : Fin 8, v.val ∉ cornerCodes →
      (neighborsOf v = 3 ↔ v.val = 2 ∨ v.val = 5) := by
  sorry

theorem only_two_center_choices :
    (Finset.univ.filter (fun v : Fin 8 =>
      v.val ∉ cornerCodes ∧ neighborsOf v = 3)) = {2,5} := by
  sorry

theorem color_separation :
    ∀ k : Mode, ∀ e : Edge, e ∈ edges k →
      side e.2.2 e.1 ≠ side e.2.2 e.2.1 ∧
      (∀ c : Color, c ≠ e.2.2 → side c e.1 = side c e.2.1) := by
  sorry

theorem cut_partitions :
    ∀ k : Mode, ∀ c : Color, ∀ a b : Node,
      active k a = true → active k b = true →
      (b ∈ reach k c a 13 ↔ side c a = side c b) := by
  sorry

theorem nonempty_sides :
    ∀ c : Color, ∃ i j : Taxon,
      side c (⟨8 + i.val, Nat.add_lt_add_left i.isLt 8⟩ : Node) = true ∧
      side c (⟨8 + j.val, Nat.add_lt_add_left j.isLt 8⟩ : Node) = false := by
  sorry

theorem four_color_intersections :
    ∀ c d : Fin 3, c ≠ d →
      (∃ a : Taxon, taxonSide c a = true ∧ taxonSide d a = true) ∧
      (∃ b : Taxon, taxonSide c b = true ∧ taxonSide d b = false) ∧
      (∃ e : Taxon, taxonSide c e = false ∧ taxonSide d e = true) ∧
      (∃ f : Taxon, taxonSide c f = false ∧ taxonSide d f = false) := by
  sorry

theorem separate_tilings :
    (Finset.univ.filter (fun v : Node => v.val < 8 ∧
      adjacent 1 2 v = true)) = {0,3,6} ∧
    (Finset.univ.filter (fun v : Node => v.val < 8 ∧
      adjacent 2 5 v = true)) = {1,7,4} := by
  sorry

theorem exact_rhombi :
    ∀ k : Mode, k ≠ 0 → ∀ f : Quad, f ∈ faces k → rhombus k f := by
  sorry

theorem core_face_counts :
    ∀ k : Mode, (edges k).length + 1 - activeCount k =
      if k.val == 0 then 1 else 3 := by
  sorry

theorem planar_proper_crossings_absent :
    ∀ k : Mode, ∀ e f : Edge, e ∈ edges k → f ∈ edges k →
      e.1 ≠ f.1 → e.1 ≠ f.2.1 → e.2.1 ≠ f.1 → e.2.1 ≠ f.2.1 →
      ¬ strictCross e.1 e.2.1 f.1 f.2.1 := by
  sorry

theorem edge_minimal_witness :
    (edges 0).length < (edges 1).length ∧
    (edges 0).length < (edges 2).length := by
  sorry

theorem five_core_edge_counts :
    (fiveEdges false).length = 13 ∧ (fiveEdges true).length = 15 := by
  sorry

theorem five_frontier_count : fiveBoundary.length = 13 := by
  sorry

theorem five_color_multiplicities :
    ∀ c : FiveColor, (fiveBoundary.filter (fun e => e.2.2 == c)).length =
      if c.val < 4 then 2 else 1 := by
  sorry

theorem five_edge_color_sound :
    ∀ filled : Bool, ∀ e : FiveEdge, e ∈ fiveEdges filled →
      fiveSide e.2.2 e.1 ≠ fiveSide e.2.2 e.2.1 ∧
      (∀ c : FiveColor, c ≠ e.2.2 → fiveSide c e.1 = fiveSide c e.2.1) := by
  sorry

theorem five_all_color_cuts :
    ∀ filled : Bool, ∀ c : FiveColor, ∀ a b : FiveNode,
      (b ∈ fiveReach filled c a 13 ↔ fiveSide c a = fiveSide c b) := by
  sorry

theorem five_only_two_diagonals :
    (Finset.univ.filter (fun p : Fin 8 × Fin 8 =>
      fiveChordable p.1 p.2 = true)) = {(1,4),(4,7)} := by
  sorry

theorem five_inserted_chords_sound :
    ∀ e : FiveEdge, e ∈ fiveChords →
      fiveSide e.2.2 e.1 ≠ fiveSide e.2.2 e.2.1 := by
  sorry

theorem five_exact_rhombi : ∀ q : FiveQuad, q ∈ fiveFaces → fiveRhombus q := by
  sorry

theorem five_no_proper_crossings :
    ∀ filled : Bool, ∀ e f : FiveEdge, e ∈ fiveEdges filled → f ∈ fiveEdges filled →
      e.1 ≠ f.1 → e.1 ≠ f.2.1 → e.2.1 ≠ f.1 → e.2.1 ≠ f.2.1 →
      ¬ fiveStrictCross e.1 e.2.1 f.1 f.2.1 := by
  sorry

theorem five_face_count :
    (fiveEdges false).length + 1 - 13 = 1 ∧
    (fiveEdges true).length + 1 - 13 = 3 := by
  sorry

theorem five_strict_edge_separation :
    (fiveEdges false).length < (fiveEdges true).length := by
  sorry

theorem greedy : ∀ m : Mode, ∀ a b : Node,
    active m a = true → active m b = true → a ≠ b →
    ∃ c : Node, adjacent m a c = true ∧ active m c = true ∧
      ham a b = ham c b + 1 := by
  sorry

theorem edge_cost : ∀ m : Mode, ∀ a b : Node, adjacent m a b = true →
    ∀ c : Node, ham a c ≤ ham b c + 1 := by
  sorry

theorem five_failure : fiveHam 1 4 = 1 ∧
    (∀ c, fiveColoredEdge false c 1 4 = false) ∧
    fiveColoredEdge true 0 1 4 = true := by
  sorry

theorem node_codes : (∀ a b : Node, (∀ c, side c a = side c b) → a = b) ∧
    (∀ a : Node, ham a a = 0) ∧ (∀ m : Mode, active m 0 = true) ∧
    (∀ m n : Mode, (∀ a, active m a = active n a) → m = n) := by
  sorry

theorem isometric {k : ℕ} (s : Fin k → Mode) (x y : Word k) (hx : allowed s x)
    (hy : allowed s y) : IsLeast {n | Travel s x y n} (weight x y) := by
  sorry

theorem distinguish {k : ℕ} : Function.Injective (fun s : Fin k → Mode => {x | allowed s x}) := by
  sorry

theorem sizes {k : ℕ} (s : Fin k → Mode) :
    faceCost s = 12*k + 3*(univ.filter (fun i => s i ≠ 0)).card := by
  sorry

theorem multiplicities (k : ℕ) :
    Fintype.card (Fin k → Mode) = 3^k ∧ Fintype.card (fullModes k) = 2^k := by
  sorry

theorem frontier_test {X W : Type} [Fintype X] [DecidableEq X] [Fintype W]
    {S : Set (Nanuq.Split X)} {G : SimpleGraph W}
    {σ : Sym2 W → Nanuq.Split X} {lab : X → W} {D : G.PlaneDrawing}
    (h : IsOuterLabelledPlanarSplitsGraph S G σ lab D) (hc : IsCircular S) :
    IsFrontierMinimal S G σ lab D ↔
      D.frontierEdges.ncard = (compatibleSplits S).ncard + 2 * (incompatibleSplits S).ncard := by
  sorry

theorem edge_test {X W : Type} [Fintype X] [DecidableEq X] [Fintype W]
    {S : Set (Nanuq.Split X)} {G : SimpleGraph W}
    {σ : Sym2 W → Nanuq.Split X} {lab : X → W} {D : G.PlaneDrawing}
    (h : IsOuterLabelledPlanarSplitsGraph S G σ lab D)
    (hp : ParallelogramFaces G (splitToHRS ∘ σ) D) :
    (splitToHRS '' S).ncard + (incPairs (splitToHRS '' S)).ncard ≤ G.edgeSet.ncard := by
  sorry

theorem patch_metric :
    (∀ x y : V, distBits x y = 0 → x = y) ∧
    (∀ e ∈ links 7, ∀ c : Color,
      (labelBit c e.1 != labelBit c e.2.1) = (c == e.2.2)) ∧
    (∀ p : Patch, ∀ x y : V, live p x = true → live p y = true → x ≠ y →
      route p x y = true) := by
  sorry

theorem patch_plane :
    (∀ a b : V, xy a = xy b → a = b) ∧
    (links 7).all (fun e =>
      (List.finRange 16).all (fun c =>
        c == e.1 || c == e.2.1 || avoids e.1 e.2.1 c) &&
      (links 7).all (fun f => e.1 == f.1 || e.1 == f.2.1 ||
        e.2.1 == f.1 || e.2.1 == f.2.1 || apart e.1 e.2.1 f.1 f.2.1)) = true := by
  sorry

theorem patch_faces : ∀ p : Patch,
    (cells p).all (checksCell p) = true ∧
    (cells p).Nodup ∧ (links p).Nodup ∧
    (links p).all (fun e => (links 7).contains e && live p e.1 && live p e.2.1) = true ∧
    ((List.finRange 16).countP (live p)) = 13 + additions p ∧
    (cells p).length = 3 + additions p ∧
    (links p).length = 15 + 2 * additions p ∧
    ((links p).countP fun e => decide (countUses p e < 2)) = 13 ∧
    (links p).all (fun e => decide (e.2.2.val < 4) || countUses p e == 0) = true := by
  sorry

theorem patch_distinct : ∀ p q : Patch, (∀ v : V, live p v = live q v) → p = q := by
  sorry

theorem strict_metric (p : Patch) (x y : V) (hx : live p x = true) (hy : live p y = true) :
    IsLeast {l | DartWalk p x y l} (distBits x y) := by
  sorry

end SplitHexagonChallenge
