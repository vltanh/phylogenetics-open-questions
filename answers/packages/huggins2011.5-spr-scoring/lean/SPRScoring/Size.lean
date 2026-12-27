module
public import SPRScoring.Eight
@[expose] public noncomputable section
namespace SPRScoring
open scoped Classical
open Finset SimpleGraph

open Branch

theorem few (t : Branch) :
    1 ≤ leaves t ∧ (leaves t = 1 → heightSum t = 0) ∧
    (leaves t = 2 → heightSum t = 2) ∧ (leaves t = 3 → heightSum t = 5) := by
  induction t with
  | leaf => simp [leaves,heightSum]
  | fork l r i j =>
    simp only [leaves,heightSum]
    omega

theorem same_size (t : Branch) (s : Branch) (e : s ∈ alternatives t) :
    leaves s = leaves t := by
  have aux (a b u : Branch) (i : u ∈ descendInto a b) : leaves u = leaves a + leaves b := by
    induction a generalizing b with
    | leaf => simp [descendInto] at i
    | fork x y l r =>
      simp only [descendInto,List.mem_cons,List.mem_append] at i
      simp only [leaves]
      rcases i with rfl|rfl|p|p
      · simp only [leaves];omega
      · simp only [leaves];omega
      · rw [l _ p,leaves];omega
      rw [r _ p,leaves];omega
  cases t with
  | leaf => simp [alternatives] at e
  | fork l r =>
    simp only [alternatives,List.mem_append] at e
    rcases e with p|p
    · exact aux l r s p
    rw [aux r l s p,leaves,add_comm]

theorem small_shift (a b : Branch) (h : leaves a ≤ 3) (n : leaves b = leaves a) :
    shift a b = 0 := by
  have := few a
  have := few b
  have eq : heightSum b = heightSum a := by omega
  simp [shift, eq]

theorem threshold (a b u v : Branch) (n : leaves a + leaves b ≤ 7)
    (e : u ∈ alternatives a) (f : v ∈ alternatives b)
    (W base l r : ℝ) (hl : base ≤ l) (hr : base ≤ r) :
    base ≤ l + r - base + 2*W*shift a u*shift b v := by
  rcases (show leaves a ≤ 3 ∨ leaves b ≤ 3 by omega) with p|p
  · rw [small_shift a u p (same_size a u e)]
    linarith
  rw [small_shift b v p (same_size b v f)]
  linarith

theorem mapBarrier :
    loss8 home8 = 107 ∧ (∀ t ∈ regrafts home8, 108 ≤ loss8 t) ∧
    aim8.1 ∈ alternatives home8.1 ∧ aim8.2 ∈ alternatives home8.2 ∧
    loss8 (aim8.1,home8.2) = 112 ∧ loss8 (home8.1,aim8.2) = 108 ∧ loss8 aim8 = 103 := by
  obtain ⟨a,b,c,d,e,f⟩ := improved8
  refine ⟨a,fun t h => ?_,c,d,e,f,b⟩
  exact of_decide_eq_true (List.all_eq_true.mp strict8 t h)

end SPRScoring
