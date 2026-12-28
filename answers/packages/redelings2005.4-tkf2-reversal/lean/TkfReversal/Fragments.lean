import TkfReversal.FragmentDefs
import TkfReversal.Paths

noncomputable section
open scoped BigOperators Classical

namespace TkfReversal

theorem boundaryWeight_sum (K : Kernel) (r : ℝ) (edge : State × State) :
    (∑ cut : Bool, boundaryWeight K r edge cut) =
      (geometricLift r K).step edge.1 edge.2 := by
  rw [Fintype.sum_bool]
  simp [boundaryWeight, geometricLift, add_comm]

theorem finite_boundary_marginal {n : ℕ} (K : Kernel) (r : ℝ)
    (edges : Fin n → State × State) :
    (∑ cut : Fin n → Bool, ∏ i, boundaryWeight K r (edges i) (cut i)) =
      ∏ i, (geometricLift r K).step (edges i).1 (edges i).2 := by
  rw [← Fintype.prod_sum]
  apply Finset.prod_congr rfl
  intro i _
  exact boundaryWeight_sum K r (edges i)

theorem product_list_get {α : Type*} (xs : List α) (f : α → ℝ) :
    (∏ i : Fin xs.length, f (xs.get i)) = (xs.map f).prod := by
  rw [← Fin.prod_ofFn, List.ofFn_comp', List.ofFn_get]

theorem walkWeight_edge_product (K : Kernel) (s : State) (w : List State) :
    walkWeight K.step K.finish s w =
      ((consecutiveEdges s w).map (fun edge => K.step edge.1 edge.2)).prod *
        K.finish (finalState s w) := by
  induction w generalizing s with
  | nil => simp [walkWeight, consecutiveEdges, finalState]
  | cons t ts ih => simp [walkWeight, consecutiveEdges, finalState, ih, mul_assoc]

theorem fragmentMarginal_eq_wordWeight (K : Kernel) (r : ℝ) (w : List State) :
    fragmentMarginal K r w = wordWeight (geometricLift r K) w := by
  cases w with
  | nil => rfl
  | cons s w =>
      change
        (∑ cut : Fin (consecutiveEdges s w).length → Bool,
          K.start s *
            (∏ i, boundaryWeight K r ((consecutiveEdges s w).get i) (cut i)) *
              ((1 - r) * K.finish (finalState s w))) =
        K.start s * walkWeight (geometricLift r K).step (geometricLift r K).finish s w
      have hprod := product_list_get (consecutiveEdges s w)
        (fun e => (geometricLift r K).step e.1 e.2)
      rw [← Finset.sum_mul, ← Finset.mul_sum, finite_boundary_marginal,
        hprod, walkWeight_edge_product]
      simp [geometricLift, mul_assoc]

theorem tkf2_hidden_fragment_formula (p : Rates) (A : Profile) :
    fragmentMarginal (fragmentKernel p) p.continuation (profileWord A) =
      profileWeight (tkf2Kernel p) A := by
  exact fragmentMarginal_eq_wordWeight (fragmentKernel p) p.continuation (profileWord A)

end TkfReversal
