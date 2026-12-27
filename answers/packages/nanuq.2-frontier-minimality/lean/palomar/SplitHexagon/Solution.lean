module

public import SplitHexagon.Main
public import SplitHexagon.Descent
public import SplitHexagon.Bouquet
public import SplitHexagon.Criteria
public import SplitHexagon.Dart
public import SplitHexagon.Geodesic
public import Nanuq.SplitsGraphs.Proposition30

@[expose] public section
namespace SplitHexagonChallenge
open SplitHexagon Nanuq External.DressHuson2004.CNA Finset

theorem outer_codes :
    ∀ t : Taxon, (outer t).val = outerNat t.val := by
  exact SplitHexagon.outer_codes

theorem base_edge_count :
    (edges 0).length = 12 ∧ (edges 1).length = 15 ∧
      (edges 2).length = 15 := by
  exact SplitHexagon.base_edge_count

theorem frontier_count : boundary.length = 12 := by
  exact SplitHexagon.frontier_count

theorem frontier_color_multiplicities :
    ∀ c : Color, (boundary.filter (fun e => e.2.2 == c)).length =
      if c.val < 3 then 2 else 1 := by
  exact SplitHexagon.frontier_color_multiplicities

theorem no_outer_chords :
    ∀ i j : Taxon, i ≠ j → adjacentCorners i j = false →
      ∀ k : Mode, ∀ c : Color,
        hasColoredEdge k c (outer i) (outer j) = false := by
  exact SplitHexagon.no_outer_chords

theorem only_three_neighbor_centers :
    ∀ v : Fin 8, v.val ∉ cornerCodes →
      (neighborsOf v = 3 ↔ v.val = 2 ∨ v.val = 5) := by
  exact SplitHexagon.only_three_neighbor_centers

theorem only_two_center_choices :
    (Finset.univ.filter (fun v : Fin 8 =>
      v.val ∉ cornerCodes ∧ neighborsOf v = 3)) = {2,5} := by
  exact SplitHexagon.only_two_center_choices

theorem color_separation :
    ∀ k : Mode, ∀ e : Edge, e ∈ edges k →
      side e.2.2 e.1 ≠ side e.2.2 e.2.1 ∧
      (∀ c : Color, c ≠ e.2.2 → side c e.1 = side c e.2.1) := by
  exact SplitHexagon.color_separation

theorem cut_partitions :
    ∀ k : Mode, ∀ c : Color, ∀ a b : Node,
      active k a = true → active k b = true →
      (b ∈ reach k c a 13 ↔ side c a = side c b) := by
  exact SplitHexagon.cut_partitions

theorem nonempty_sides :
    ∀ c : Color, ∃ i j : Taxon,
      side c (⟨8 + i.val, Nat.add_lt_add_left i.isLt 8⟩ : Node) = true ∧
      side c (⟨8 + j.val, Nat.add_lt_add_left j.isLt 8⟩ : Node) = false := by
  exact SplitHexagon.nonempty_sides

theorem four_color_intersections :
    ∀ c d : Fin 3, c ≠ d →
      (∃ a : Taxon, taxonSide c a = true ∧ taxonSide d a = true) ∧
      (∃ b : Taxon, taxonSide c b = true ∧ taxonSide d b = false) ∧
      (∃ e : Taxon, taxonSide c e = false ∧ taxonSide d e = true) ∧
      (∃ f : Taxon, taxonSide c f = false ∧ taxonSide d f = false) := by
  exact SplitHexagon.four_color_intersections

theorem separate_tilings :
    (Finset.univ.filter (fun v : Node => v.val < 8 ∧
      adjacent 1 2 v = true)) = {0,3,6} ∧
    (Finset.univ.filter (fun v : Node => v.val < 8 ∧
      adjacent 2 5 v = true)) = {1,7,4} := by
  exact SplitHexagon.separate_tilings

theorem exact_rhombi :
    ∀ k : Mode, k ≠ 0 → ∀ f : Quad, f ∈ faces k → rhombus k f := by
  exact SplitHexagon.exact_rhombi

theorem core_face_counts :
    ∀ k : Mode, (edges k).length + 1 - activeCount k =
      if k.val == 0 then 1 else 3 := by
  exact SplitHexagon.core_face_counts

theorem planar_proper_crossings_absent :
    ∀ k : Mode, ∀ e f : Edge, e ∈ edges k → f ∈ edges k →
      e.1 ≠ f.1 → e.1 ≠ f.2.1 → e.2.1 ≠ f.1 → e.2.1 ≠ f.2.1 →
      ¬ strictCross e.1 e.2.1 f.1 f.2.1 := by
  exact SplitHexagon.planar_proper_crossings_absent

theorem edge_minimal_witness :
    (edges 0).length < (edges 1).length ∧
    (edges 0).length < (edges 2).length := by
  exact SplitHexagon.edge_minimal_witness

theorem five_core_edge_counts :
    (fiveEdges false).length = 13 ∧ (fiveEdges true).length = 15 := by
  exact SplitHexagon.five_core_edge_counts

theorem five_frontier_count : fiveBoundary.length = 13 := by
  exact SplitHexagon.five_frontier_count

theorem five_color_multiplicities :
    ∀ c : FiveColor, (fiveBoundary.filter (fun e => e.2.2 == c)).length =
      if c.val < 4 then 2 else 1 := by
  exact SplitHexagon.five_color_multiplicities

theorem five_edge_color_sound :
    ∀ filled : Bool, ∀ e : FiveEdge, e ∈ fiveEdges filled →
      fiveSide e.2.2 e.1 ≠ fiveSide e.2.2 e.2.1 ∧
      (∀ c : FiveColor, c ≠ e.2.2 → fiveSide c e.1 = fiveSide c e.2.1) := by
  exact SplitHexagon.five_edge_color_sound

theorem five_all_color_cuts :
    ∀ filled : Bool, ∀ c : FiveColor, ∀ a b : FiveNode,
      (b ∈ fiveReach filled c a 13 ↔ fiveSide c a = fiveSide c b) := by
  exact SplitHexagon.five_all_color_cuts

theorem five_only_two_diagonals :
    (Finset.univ.filter (fun p : Fin 8 × Fin 8 =>
      fiveChordable p.1 p.2 = true)) = {(1,4),(4,7)} := by
  exact SplitHexagon.five_only_two_diagonals

theorem five_inserted_chords_sound :
    ∀ e : FiveEdge, e ∈ fiveChords →
      fiveSide e.2.2 e.1 ≠ fiveSide e.2.2 e.2.1 := by
  exact SplitHexagon.five_inserted_chords_sound

theorem five_exact_rhombi : ∀ q : FiveQuad, q ∈ fiveFaces → fiveRhombus q := by
  exact SplitHexagon.five_exact_rhombi

theorem five_no_proper_crossings :
    ∀ filled : Bool, ∀ e f : FiveEdge, e ∈ fiveEdges filled → f ∈ fiveEdges filled →
      e.1 ≠ f.1 → e.1 ≠ f.2.1 → e.2.1 ≠ f.1 → e.2.1 ≠ f.2.1 →
      ¬ fiveStrictCross e.1 e.2.1 f.1 f.2.1 := by
  exact SplitHexagon.five_no_proper_crossings

theorem five_face_count :
    (fiveEdges false).length + 1 - 13 = 1 ∧
    (fiveEdges true).length + 1 - 13 = 3 := by
  exact SplitHexagon.five_face_count

theorem five_strict_edge_separation :
    (fiveEdges false).length < (fiveEdges true).length := by
  exact SplitHexagon.five_strict_edge_separation

theorem greedy : ∀ m : Mode, ∀ a b : Node,
    active m a = true → active m b = true → a ≠ b →
    ∃ c : Node, adjacent m a c = true ∧ active m c = true ∧
      ham a b = ham c b + 1 := by
  exact SplitHexagon.greedy

theorem edge_cost : ∀ m : Mode, ∀ a b : Node, adjacent m a b = true →
    ∀ c : Node, ham a c ≤ ham b c + 1 := by
  exact SplitHexagon.edge_cost

theorem five_failure : fiveHam 1 4 = 1 ∧
    (∀ c, fiveColoredEdge false c 1 4 = false) ∧
    fiveColoredEdge true 0 1 4 = true := by
  exact SplitHexagon.five_failure

theorem node_codes : (∀ a b : Node, (∀ c, side c a = side c b) → a = b) ∧
    (∀ a : Node, ham a a = 0) ∧ (∀ m : Mode, active m 0 = true) ∧
    (∀ m n : Mode, (∀ a, active m a = active n a) → m = n) := by
  exact SplitHexagon.node_codes

theorem isometric {k : ℕ} (s : Fin k → Mode) (x y : Word k) (hx : allowed s x)
    (hy : allowed s y) : IsLeast {n | Travel s x y n} (weight x y) := by
  exact SplitHexagon.isometric s x y hx hy

theorem distinguish {k : ℕ} : Function.Injective (fun s : Fin k → Mode => {x | allowed s x}) := by
  exact SplitHexagon.distinguish

theorem sizes {k : ℕ} (s : Fin k → Mode) :
    faceCost s = 12*k + 3*(univ.filter (fun i => s i ≠ 0)).card := by
  exact SplitHexagon.sizes s

theorem multiplicities (k : ℕ) :
    Fintype.card (Fin k → Mode) = 3^k ∧ Fintype.card (fullModes k) = 2^k := by
  exact SplitHexagon.multiplicities k

theorem frontier_test {X W : Type} [Fintype X] [DecidableEq X] [Fintype W]
    {S : Set (Nanuq.Split X)} {G : SimpleGraph W}
    {σ : Sym2 W → Nanuq.Split X} {lab : X → W} {D : G.PlaneDrawing}
    (h : IsOuterLabelledPlanarSplitsGraph S G σ lab D) (hc : IsCircular S) :
    IsFrontierMinimal S G σ lab D ↔
      D.frontierEdges.ncard = (compatibleSplits S).ncard + 2 * (incompatibleSplits S).ncard := by
  exact SplitHexagon.frontier_test h hc

theorem edge_test {X W : Type} [Fintype X] [DecidableEq X] [Fintype W]
    {S : Set (Nanuq.Split X)} {G : SimpleGraph W}
    {σ : Sym2 W → Nanuq.Split X} {lab : X → W} {D : G.PlaneDrawing}
    (h : IsOuterLabelledPlanarSplitsGraph S G σ lab D)
    (hp : ParallelogramFaces G (splitToHRS ∘ σ) D) :
    (splitToHRS '' S).ncard + (incPairs (splitToHRS '' S)).ncard ≤ G.edgeSet.ncard := by
  exact SplitHexagon.edge_test h hp

theorem patch_metric :
    (∀ x y : V, distBits x y = 0 → x = y) ∧
    (∀ e ∈ links 7, ∀ c : Color,
      (labelBit c e.1 != labelBit c e.2.1) = (c == e.2.2)) ∧
    (∀ p : Patch, ∀ x y : V, live p x = true → live p y = true → x ≠ y →
      route p x y = true) := by
  exact SplitHexagon.patch_metric

theorem patch_plane :
    (∀ a b : V, xy a = xy b → a = b) ∧
    (links 7).all (fun e =>
      (List.finRange 16).all (fun c =>
        c == e.1 || c == e.2.1 || avoids e.1 e.2.1 c) &&
      (links 7).all (fun f => e.1 == f.1 || e.1 == f.2.1 ||
        e.2.1 == f.1 || e.2.1 == f.2.1 || apart e.1 e.2.1 f.1 f.2.1)) = true := by
  exact SplitHexagon.patch_plane

theorem patch_faces : ∀ p : Patch,
    (cells p).all (checksCell p) = true ∧
    (cells p).Nodup ∧ (links p).Nodup ∧
    (links p).all (fun e => (links 7).contains e && live p e.1 && live p e.2.1) = true ∧
    ((List.finRange 16).countP (live p)) = 13 + additions p ∧
    (cells p).length = 3 + additions p ∧
    (links p).length = 15 + 2 * additions p ∧
    ((links p).countP fun e => decide (countUses p e < 2)) = 13 ∧
    (links p).all (fun e => decide (e.2.2.val < 4) || countUses p e == 0) = true := by
  exact SplitHexagon.patch_faces

theorem patch_distinct : ∀ p q : Patch, (∀ v : V, live p v = live q v) → p = q := by
  exact SplitHexagon.patch_distinct

theorem strict_metric (p : Patch) (x y : V) (hx : live p x = true) (hy : live p y = true) :
    IsLeast {l | DartWalk p x y l} (distBits x y) := by
  exact SplitHexagon.strict_metric p x y hx hy

end SplitHexagonChallenge
