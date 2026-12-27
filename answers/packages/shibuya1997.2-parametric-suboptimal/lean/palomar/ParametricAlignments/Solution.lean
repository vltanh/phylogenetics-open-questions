module

public import ParametricAlignments.Main

public section

open scoped BigOperators

namespace ParametricAlignmentsChallenge

theorem certify_cell_from_corners {d : ℕ} (baseline : Set (Form d)) (cell : Cell d)
    (hSelected : cell.baseline ∈ baseline)
    (hVertices : ∀ j, ∀ other ∈ baseline, eval cell.baseline (cell.corner j) ≤ eval other (cell.corner j))
    (point : Point d) (hPoint : inCell cell point) :
    IsLeast { y | ∃ form ∈ baseline, eval form point = y } (eval cell.baseline point) := by
  exact ParametricAlignments.certify_cell_from_corners baseline cell hSelected hVertices point hPoint

theorem threshold_witness_for_path {d : ℕ} (domain : Set (Point d)) (opt : Point d → ℝ)
    (cells : List (Cell d)) (hDiagram : certified domain opt cells)
    (form slack : Form d) (multiplier : ℝ) :
    (∃ θ ∈ domain, eval form θ ≤ limit opt multiplier slack θ) ↔
      (∃ v, witness cells v ∧ eval form v ≤ limit opt multiplier slack v) := by
  exact ParametricAlignments.threshold_witness_for_path domain opt cells hDiagram form slack multiplier

theorem exact_validity_region {d : ℕ} (domain : Set (Point d)) (opt : Point d → ℝ)
    (baseline : Set (Form d)) (hForms : isEnvelope domain opt baseline)
    (form slack : Form d) (multiplier : ℝ) (hMultiplier : 0 ≤ multiplier)
    (point : Point d) (hPoint : point ∈ domain) :
    eval form point ≤ limit opt multiplier slack point ↔
      ∀ p ∈ baseline, eval form point - multiplier * eval p point - eval slack point ≤ 0 := by
  exact ParametricAlignments.exact_validity_region domain opt baseline hForms form slack multiplier hMultiplier point hPoint

theorem path_cost_composes {n d : ℕ} {Label : Type} (initial rest : Path n d Label) (v : Point d) :
    pathCost (initial ++ rest) v = pathCost initial v + pathCost rest v := by
  exact ParametricAlignments.path_cost_composes initial rest v

theorem exact_prefix_witness {n d : ℕ} {Label : Type} (graph : DAG n d Label)
    (domain : Set (Point d)) (opt : Point d → ℝ) (cells : List (Cell d))
    (hDiagram : certified domain opt cells) (slack : Form d) (multiplier : ℝ)
    (endpoint : Fin n) (initial : Path n d Label)
    (_hInitial : walks graph graph.start endpoint initial) :
    qualifyingCompletion graph domain (limit opt multiplier slack) endpoint initial ↔
      ∃ v, witness cells v ∧ ∃ suffix,
        isMinimum graph endpoint graph.finish v suffix ∧
          pathCost initial v + suffix ≤ limit opt multiplier slack v := by
  exact ParametricAlignments.exact_prefix_witness graph domain opt cells hDiagram slack multiplier endpoint initial _hInitial

theorem witness_cannot_revive {n d : ℕ} {Label : Type} (graph : DAG n d Label)
    (point : Point d) (cutoff : ℝ) (edge : Edge n d Label) (initial : Path n d Label)
    (current following : ℝ) (hEdge : edge ∈ graph.edges)
    (hCurrent : isMinimum graph edge.source graph.finish point current)
    (hFollowing : isMinimum graph edge.target graph.finish point following)
    (qualifies : pathCost (initial ++ [edge]) point + following ≤ cutoff) :
    pathCost initial point + current ≤ cutoff := by
  exact ParametricAlignments.witness_cannot_revive graph point cutoff edge initial current following hEdge hCurrent hFollowing qualifies

theorem edge_label_has_witness {n d : ℕ} {Label : Type} (graph : DAG n d Label)
    (domain : Set (Point d)) (opt : Point d → ℝ) (cells : List (Cell d))
    (hDiagram : certified domain opt cells) (slack : Form d) (multiplier : ℝ) (label : Label) :
    possibleLabel graph domain (limit opt multiplier slack) label ↔
      ∃ v, witness cells v ∧ ∃ e ∈ graph.edges, e.label = some label ∧ ∃ head tail,
        isMinimum graph graph.start e.source v head ∧ isMinimum graph e.target graph.finish v tail ∧
        head + eval e.cost v + tail ≤ limit opt multiplier slack v := by
  exact ParametricAlignments.edge_label_has_witness graph domain opt cells hDiagram slack multiplier label

theorem label_avoidance_has_witness {n d : ℕ} {Label : Type} (graph : DAG n d Label)
    (domain : Set (Point d)) (opt : Point d → ℝ) (cells : List (Cell d))
    (hDiagram : certified domain opt cells) (slack : Form d) (multiplier : ℝ) (label : Label) :
    (∃ θ ∈ domain, ∃ path, walks graph graph.start graph.finish path ∧ omitsLabel label path ∧
      pathCost path θ ≤ limit opt multiplier slack θ) ↔
    (∃ v, witness cells v ∧ ∃ path, walks graph graph.start graph.finish path ∧ omitsLabel label path ∧
      pathCost path v ≤ limit opt multiplier slack v) := by
  exact ParametricAlignments.label_avoidance_has_witness graph domain opt cells hDiagram slack multiplier label

theorem departure_layer_matches_class {n : ℕ} (reference used : List (Fin n × Fin n)) (i : ℕ) :
    advancesCounter reference i 0 used i ↔ departures reference used = i := by
  exact ParametricAlignments.departure_layer_matches_class reference used i

end ParametricAlignmentsChallenge
