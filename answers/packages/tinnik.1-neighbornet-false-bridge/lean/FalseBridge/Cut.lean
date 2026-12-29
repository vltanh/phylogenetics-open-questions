module

public import FalseBridge.CutDefs

@[expose] public section

namespace FalseBridge

private lemma cut_atom {X : Type*} [DecidableEq X] [Fintype X] (A : Finset X) (a b : X) :
    cutSum A (edgeAtom a b) = crosses A a b := by
  simp [cutSum, edgeAtom, crosses, mul_add, Finset.sum_add_distrib,
    mul_ite]

private lemma cut_linear {X : Type*} [DecidableEq X] [Fintype X]
    (A : Finset X) (D E : X → X → ℚ) :
    cutSum A (fun x y => D x y + E x y) = cutSum A D + cutSum A E := by
  simp [cutSum, mul_add, Finset.sum_add_distrib]

private lemma cut_scale {X : Type*} [DecidableEq X] [Fintype X]
    (A : Finset X) (D : X → X → ℚ) (c : ℚ) :
    cutSum A (fun x y => c * D x y) = c * cutSum A D := by
  simp only [cutSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem row_payment {X : Type*} [DecidableEq X] [Fintype X]
    (A : Finset X) (q : Fin 4 → X) (p : Law) :
    cutSum A (rowScore q p) = payment A q p := by
  unfold rowScore payment
  simp only [cut_scale, cut_linear, cut_atom]

set_option maxHeartbeats 900000 in
theorem row_bound {X : Type*} [DecidableEq X]
    (A : Finset X) (q : Fin 4 → X) (p : Law) (hp : Legal p) :
    payment A q p ≤ maximumRow A q ∧
    (payment A q p = maximumRow A q ↔ respects A q p) := by
  obtain ⟨h0,h1,h2,hs⟩ := hp
  by_cases a : q 0 ∈ A <;> by_cases b : q 1 ∈ A <;>
    by_cases c : q 2 ∈ A <;> by_cases d : q 3 ∈ A <;>
    norm_num [payment, maximumRow, respects, blockHits, crosses, incidence, a,b,c,d] <;>
    constructor <;> first | linarith | (constructor <;> intro <;> linarith)

theorem matrix_cut {X ι : Type*} [DecidableEq X] [Fintype X] [Fintype ι]
    (A : Finset X) (q : ι → Fin 4 → X) (p : ι → Law) :
    cutSum A (matrix q p) = ∑ i, payment A (q i) (p i) := by
  simp only [← row_payment, cutSum, matrix, Finset.mul_sum]
  conv_lhs =>
    enter [2, x]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

theorem cut_characterization {X ι : Type*} [DecidableEq X] [Fintype X] [Fintype ι]
    (A : Finset X) (q : ι → Fin 4 → X) (p : ι → Law) (hp : ∀ i, Legal (p i)) :
    cutSum A (matrix q p) ≤ ∑ i, maximumRow A (q i) ∧
    (saturated q (matrix q p) A ↔ ∀ i, respects A (q i) (p i)) := by
  have hh (i : ι) := row_bound A (q i) (p i) (hp i)
  rw [saturated, matrix_cut]
  refine ⟨Finset.sum_le_sum (fun i _ => (hh i).1), ?_⟩
  rw [Finset.sum_eq_sum_iff_of_le (fun i _ => (hh i).1)]
  simp only [Finset.mem_univ, forall_const]
  exact forall_congr' (fun i => (hh i).2)

theorem representation_invariant {X ι : Type*} [DecidableEq X] [Fintype X] [Fintype ι]
    (A : Finset X) (q : ι → Fin 4 → X) (p p' : ι → Law)
    (hp : ∀ i, Legal (p i)) (hp' : ∀ i, Legal (p' i))
    (h : matrix q p = matrix q p') :
    (∀ i, respects A (q i) (p i)) ↔ ∀ i, respects A (q i) (p' i) := by
  rw [← (cut_characterization A q p hp).2, h, (cut_characterization A q p' hp').2]

end FalseBridge
