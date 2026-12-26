module

public import DynamicLikelihood.Model
import all DynamicLikelihood.Model

public noncomputable section

namespace DynamicLikelihood

open scoped BigOperators
open Matrix

theorem unary_edge_sums_to_factor {State : Type*} [Fintype State] [DecidableEq State]
    (unary : State → ℝ) (pinned x : State) :
    (∑ y, unaryEdge unary pinned x y) = unary x := by
  simp [unaryEdge]

theorem conditional_join_keeps_boundary
    {State Left Right : Type*} [Fintype Left] [Fintype Right]
    (left : State → Left → ℝ) (right : State → Right → ℝ) (x : State) :
    (∑ a, ∑ b, left x a * right x b) =
      conditionalLeft left x * conditionalLeft right x := by
  unfold conditionalLeft
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun a _ => (Finset.mul_sum _ _ _).symm)

theorem conditional_join_sums_boundary
    {State Left Right : Type*} [Fintype State] [Fintype Left] [Fintype Right]
    (left : State → Left → ℝ) (right : State → Right → ℝ) :
    (∑ x, ∑ a, ∑ b, left x a * right x b) =
      ∑ x, conditionalLeft left x * conditionalLeft right x := by
  exact Finset.sum_congr rfl (fun x _ => conditional_join_keeps_boundary left right x)

/-- Fix the retained boundary and sum each eliminated boundary assignment. -/
theorem conditional_join_retained_boundary
    {Kept Eliminated Left Right : Type*} [Fintype Eliminated] [Fintype Left] [Fintype Right]
    (left : Kept → Eliminated → Left → ℝ)
    (right : Kept → Eliminated → Right → ℝ) (x : Kept) :
    (∑ s, ∑ a, ∑ b, left x s a * right x s b) =
      ∑ s, conditionalLeft (left x) s * conditionalLeft (right x) s :=
  conditional_join_sums_boundary (left x) (right x)

theorem three_coordinates_per_join {Vertex : Type*} [DecidableEq Vertex]
    (a b : Finset Vertex) (shared : Vertex)
    (smallA : a.card ≤ 2) (smallB : b.card ≤ 2)
    (commonA : shared ∈ a) (commonB : shared ∈ b) :
    (a ∪ b).card ≤ 3 := by
  have hn := Finset.card_pos.mpr ⟨shared, Finset.mem_inter.mpr ⟨commonA, commonB⟩⟩
  have hc := Finset.card_union_add_card_inter a b
  omega

/-- A join enumerates assignments to at most three coordinates. -/
theorem join_assignment_bound {Vertex State : Type*} [DecidableEq Vertex]
    [Fintype State] [Nonempty State] (a b : Finset Vertex) (shared : Vertex)
    (smallA : a.card ≤ 2) (smallB : b.card ≤ 2)
    (commonA : shared ∈ a) (commonB : shared ∈ b) :
    Fintype.card (↑(a ∪ b) → State) ≤ Fintype.card State ^ 3 := by
  classical
  rw [Fintype.card_fun, Fintype.card_coe]
  exact Nat.pow_le_pow_right Fintype.card_pos (three_coordinates_per_join a b shared
    smallA smallB commonA commonB)

theorem decorated_matrix_message {State : Type*} [Fintype State]
    (incoming : Matrix State State ℝ) (weights next : State → ℝ) :
    (decorate incoming weights).mulVec next =
      incoming.mulVec (fun y => weights y * next y) := by
  funext x
  simp only [Matrix.mulVec, dotProduct, decorate, mul_assoc]

theorem ordered_path_append {State : Type*} [Fintype State] [DecidableEq State]
    (left right : List (Matrix State State ℝ)) :
    pathValue (left ++ right) = pathValue left * pathValue right := by
  induction left with
  | nil => simp [pathValue]
  | cons a as ih => simp [pathValue] at ih ⊢; rw [ih, mul_assoc]

theorem path_message_cons {State : Type*} [Fintype State] [DecidableEq State]
    (first : Matrix State State ℝ) (suffix : List (Matrix State State ℝ)) :
    pathMessage (first :: suffix) = first.mulVec (pathMessage suffix) := by
  simp only [pathMessage, pathValue, List.foldr_cons]
  exact (Matrix.mulVec_mulVec _ _ _).symm

private theorem path_message_empty {State : Type*} [Fintype State] [DecidableEq State] :
    pathMessage ([] : List (Matrix State State ℝ)) = fun _ => 1 := by
  simp [pathMessage, pathValue]

theorem preferred_to_virtual_preserves_message
    {State : Type*} [Fintype State] [DecidableEq State]
    (incoming : Matrix State State ℝ)
    (unary : State → ℝ) (virtual : List (State → ℝ))
    (suffix : List (Matrix State State ℝ)) :
    pathMessage (decorate incoming (sideProduct unary virtual) :: suffix) =
      pathMessage [decorate incoming (sideProduct unary (virtual ++ [pathMessage suffix]))] := by
  rw [path_message_cons, path_message_cons, path_message_empty]
  simp [decorated_matrix_message, sideProduct, List.map_append, List.prod_append, mul_assoc]

theorem root_aggregates_prior {State : Type*} [Fintype State] [DecidableEq State]
    (prior : State → ℝ) (suffix : List (Matrix State State ℝ)) :
    (∑ x, pathMessage (decorate (1 : Matrix State State ℝ) prior :: suffix) x) =
      ∑ x, prior x * pathMessage suffix x := by
  rw [path_message_cons, decorated_matrix_message, Matrix.one_mulVec]

theorem suppress_unobserved_vertex {State : Type*} [Fintype State]
    (incoming outgoing : Matrix State State ℝ) (below : State → ℝ) :
    incoming.mulVec (outgoing.mulVec below) = (incoming * outgoing).mulVec below :=
  Matrix.mulVec_mulVec _ _ _

theorem join_work_bound (states budget changed : ℕ)
    (work : Fin changed → ℕ) (changes : changed ≤ budget)
    (per_join : ∀ i, work i ≤ states ^ 3) :
    (∑ i, work i) ≤ budget * states ^ 3 := by
  calc
    _ ≤ ∑ _i : Fin changed, states ^ 3 := Finset.sum_le_sum (fun i _ => per_join i)
    _ = changed * states ^ 3 := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ changes

end DynamicLikelihood
