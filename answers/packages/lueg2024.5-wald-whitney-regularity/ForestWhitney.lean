import WaldGroves
import GrassmannFrames

noncomputable section
namespace WaldWhitney
open Filter Topology Set
attribute [local instance] Classical.propDecidable

/-- Finite acyclic graph with labelled vertices. Wald topologies also require
each unlabelled vertex to have degree at least three; the proof covers graphs
with redundant unlabelled vertices as well. -/
structure Forest (Tax V : Type*) where
  graph : SimpleGraph V
  forest : graph.IsAcyclic
  label : Tax ↪ V

variable {Tax V U : Type*} [Fintype Tax] [Fintype V] [Fintype U]

abbrev edges (G : Forest Tax V) := ↥G.graph.edgeSet

noncomputable instance (G : Forest Tax V) : Fintype (edges G) := Fintype.ofFinite _

def canonicalPath (G : Forest Tax V) {a b : V} (h : G.graph.Reachable a b) : G.graph.Path a b := by
  classical
  exact (Classical.choice h).toPath

omit [Fintype Tax] [Fintype V] in
theorem canonicalPath_unique (G : Forest Tax V) {a b : V} (h : G.graph.Reachable a b)
    (z : G.graph.Path a b) : canonicalPath G h=z := G.forest.path_unique _ _

def forestChart (G : Forest Tax V) : PathChart (Tax×Tax) (edges G) where
  present p := decide (G.graph.Reachable (G.label p.1) (G.label p.2))
  path p := if h : G.graph.Reachable (G.label p.1) (G.label p.2) then
    Finset.univ.filter (fun e : edges G => e.val ∈ (canonicalPath G h).val.edges)
    else ∅

omit [Fintype Tax] in
/-- Frozen coordinates include the diagonal (empty path) and pairs in
different forest components. -/
theorem forest_diagonal (G : Forest Tax V) (t : Coord (edges G)) (a : Tax) :
    parameter (forestChart G) t (a,a)=1 := by
  have h : G.graph.Reachable (G.label a) (G.label a) := .rfl
  let idp : G.graph.Path (G.label a) (G.label a) := ⟨.nil,SimpleGraph.Walk.IsPath.nil⟩
  have eq := canonicalPath_unique G h idp
  simp [parameter,pathSum,forestChart,h,eq,idp]

omit [Fintype Tax] in
theorem forest_disconnected (G : Forest Tax V) (t : Coord (edges G)) (a b : Tax)
    (h : ¬ G.graph.Reachable (G.label a) (G.label b)) : parameter (forestChart G) t (a,b)=0 := by
  simp [parameter,forestChart,h]

omit [Fintype Tax] in
theorem forest_connected_product (G : Forest Tax V) (q : Coord (edges G)) (a b : Tax)
    (h : G.graph.Reachable (G.label a) (G.label b)) :
    productChart (forestChart G) q (a,b) =
      ∏ e ∈ Finset.univ.filter (fun e : edges G => e.val ∈ (canonicalPath G h).val.edges), q e := by
  simp [productChart,forestChart,h]

/-- Definition 3.3.4(B), evaluated on products along the unique graph
paths of two labelled forests related by the grove frontier condition. -/
theorem forest_whitney_b (G : Forest Tax V) (H : Forest Tax U)
    (frontier : Grove (forestChart H) ⊆ closure (Grove (forestChart G)))
    (x y : ℕ → Coord (Tax×Tax)) (p : Coord (Tax×Tax))
    (upper : ∀ n, x n∈Grove (forestChart G)) (lower : ∀ n, y n∈Grove (forestChart H))
    (base : p∈Grove (forestChart H)) (xp : Tendsto x atTop (𝓝 p)) (yp : Tendsto y atTop (𝓝 p))
    (C T : Submodule ℝ (Coord (Tax×Tax))) (lines : PlaneLimit (fun n => secantLine (x n) (y n)) C)
    (planes : PlaneLimit (fun n => chartTangent (forestChart G) (x n)) T) : C ≤ T :=
  wald_whitney_b _ _ frontier x y p upper lower base xp yp C T lines planes

theorem forest_whitney_b_frames (G : Forest Tax V) (H : Forest Tax U)
    (frontier : Grove (forestChart H) ⊆ closure (Grove (forestChart G)))
    (x y : ℕ → Coord (Tax×Tax)) (p : Coord (Tax×Tax))
    (upper : ∀ n, x n∈Grove (forestChart G)) (lower : ∀ n, y n∈Grove (forestChart H))
    (base : p∈Grove (forestChart H)) (xp : Tendsto x atTop (𝓝 p)) (yp : Tendsto y atTop (𝓝 p))
    (C T : Submodule ℝ (Coord (Tax×Tax))) (lines : GrassmannLimit (fun n => secantLine (x n) (y n)) C)
    (planes : GrassmannLimit (fun n => chartTangent (forestChart G) (x n)) T) : C ≤ T :=
  forest_whitney_b G H frontier x y p upper lower base xp yp C T lines.planeLimit planes.planeLimit

end WaldWhitney
