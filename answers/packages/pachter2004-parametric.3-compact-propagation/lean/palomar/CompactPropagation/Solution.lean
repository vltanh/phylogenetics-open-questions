import CompactPropagation.Results

noncomputable section

namespace CompactPropagationChallenge

open CompactPropagation

/-- Theorem 1: the simultaneous gate-flow formulation projects to the root. -/
theorem gate_flow_exact {G E : Type} [Fintype G] [Fintype E] [DecidableEq G] {d : ℕ}
    (C : PropagationCircuit G E d) (rank : G → ℕ) (P : G → Set (Point d))
    (hvalid : CircuitValid C rank) (hvalue : CircuitValue C P) :
    {x | ∃ y z, FlowFeasible C y z ∧ x = flowPoint C z} = P C.root := by
  exact CompactPropagation.gate_flow_exact C rank P hvalid hvalue

/-- Section 2: one upper-potential constraint per gate operation describes the normal cone. -/
theorem normal_cone_from_gate_potentials {G E : Type}
    [Fintype G] [Fintype E] [DecidableEq G] {d : ℕ}
    (C : PropagationCircuit G E d) (rank : G → ℕ) (P : G → Set (Point d))
    (leaf : G → Point d) (x u : Point d)
    (hvalid : CircuitValid C rank) (hvalue : CircuitValue C P)
    (hpoints : ∀ g, C.kind g = .leaf → C.leafPolytope g = {leaf g})
    (hx : x ∈ P C.root) :
    (∀ y ∈ P C.root, dot u y ≤ dot u x) ↔
      ∃ p, UpperPotentials C leaf u p ∧ p C.root = dot u x := by
  exact CompactPropagation.normal_cone_from_gate_potentials C rank P leaf x u hvalid hvalue hpoints hx

/-- Theorem 2: the single support test for a prescribed endpoint prefix. -/
theorem prefix_support_test {d : ℕ} (P : Set (Point d)) (lo hi : Point d)
    (B : Finset (Fin d)) (upper : Fin d → Bool)
    (hbox : ∀ x ∈ P, ∀ j ∈ B, lo j ≤ x j ∧ x j ≤ hi j) :
    (fiber P lo hi B upper).Nonempty ↔
      ∃ x ∈ P, prefixScore B upper x =
        ∑ j ∈ B, (cond (upper j) (hi j) (-lo j)) := by
  exact CompactPropagation.prefix_support_test P lo hi B upper hbox

/-- Theorem 2: each endpoint fiber contributes exactly its root vertices. -/
theorem endpoint_fiber_vertices {d : ℕ} (P : Set (Point d)) (lo hi : Point d)
    (B : Finset (Fin d)) (upper : Fin d → Bool) (x : Point d)
    (hbox : ∀ y ∈ P, ∀ j ∈ B, lo j ≤ y j ∧ y j ≤ hi j) :
    IsVertexOf (fiber P lo hi B upper) x ↔
      IsVertexOf P x ∧ ∀ j ∈ B, x j = endpoint lo hi upper j := by
  exact CompactPropagation.endpoint_fiber_vertices P lo hi B upper x hbox

/-- Theorem 3: the incidence image has L1 norm twice the cut size. -/
theorem cut_norm_identity {n d : ℕ} (u v : Fin d → Fin n) (K : ℕ)
    (s : Fin n → Bool) :
    (∑ j, |translatedCutPoint u v K s j - (radius K : ℝ)|) =
      2 * (cutSize u v s : ℝ) := by
  exact CompactPropagation.cut_norm_identity u v K s

/-- Theorem 3: a width-six unit-label layered graph realizes the hard summaries. -/
theorem layered_cut_realization {n d : ℕ} (u v : Fin d → Fin n) (K : ℕ)
    (hloop : ∀ j, u j ≠ v j) (hK : 2 ≤ K) (hKd : K ≤ d) :
    ∃ (arcs : List (List (LayerArc (Fin 6) d))) (a b : Fin 6),
      arcs.length ≤ (max n d + 2) * (2 * d * K + 2) ∧
      (∀ row ∈ arcs, row.length ≤ 6 ∧
        row.Pairwise (fun e f => e.tail ≠ f.tail ∨ e.head ≠ f.head) ∧
        ∀ e ∈ row, unitOrZero e.weight) ∧
      pathImages arcs a b = Set.range (translatedCutPoint u v K) ∪ crossPoints d K := by
  exact CompactPropagation.layered_cut_realization u v K hloop hK hKd

/-- Theorem 3: every listed axis point is exposed, and completeness detects Max Cut. -/
theorem listed_vertices_complete_iff {n d : ℕ} (u v : Fin d → Fin n) (K : ℕ)
    (hK : 2 ≤ K) (hKd : K ≤ d) :
    crossPoints d K ⊆ {x | IsVertexOf (hardPolytope u v K) x} ∧
    ({x | IsVertexOf (hardPolytope u v K) x} = crossPoints d K ↔
      ∀ s : Fin n → Bool, cutSize u v s < K) := by
  exact CompactPropagation.listed_vertices_complete_iff u v K hK hKd

end CompactPropagationChallenge
