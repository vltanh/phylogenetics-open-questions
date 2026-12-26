module

public import LongEdgeParsimony.Core
public import LongEdgeParsimony.Forest

@[expose] public section

namespace LongEdgeParsimonyProof

open LongEdgeParsimony Finset

variable {V : Type*}

noncomputable def ends (e : Sym2 V) : V × V :=
  @Quotient.out (V × V) (Sym2.Rel.setoid V) e

theorem ends_pair (e : Sym2 V) : s((ends e).1,(ends e).2) = e :=
  @Quotient.out_eq (V × V) (Sym2.Rel.setoid V) e

theorem ends_mem (v : V) (e : Sym2 V) : v ∈ e ↔ v = (ends e).1 ∨ v = (ends e).2 := by
  conv_lhs => rw [← ends_pair e]
  exact Sym2.mem_iff

variable [DecidableEq V] [Fintype V] {M b : ℕ}

theorem boundary_iff (T : LongEdgeParsimony.BinaryTree V) (U : Finset V)
    (e : Sym2 V) (he : e ∈ Edges T) :
    e ∈ Boundary T U ↔ ((ends e).1 ∈ U) ≠ ((ends e).2 ∈ U) := by
  simp only [Boundary, mem_filter, he, true_and, ends_mem, and_or_left, exists_or,
    exists_eq_right, ne_eq, eq_iff_iff]
  tauto

theorem boundary_complement (T : LongEdgeParsimony.BinaryTree V) (U : Finset V) :
    Boundary T Uᶜ = Boundary T U := by
  ext e
  by_cases h : e ∈ Edges T
  · simp only [boundary_iff _ _ _ h, mem_compl, ne_eq, eq_iff_iff]
    tauto
  · simp [Boundary,h]

theorem bits_boundary (T : LongEdgeParsimony.BinaryTree V) (A : V → Bool) :
    Boundary T (univ.filter (fun v => A v = true)) =
    (Edges T).filter (fun e => A (ends e).1 ≠ A (ends e).2) := by
  ext e
  by_cases h : e ∈ Edges T
  · rw [boundary_iff T _ e h]
    cases hx : A (ends e).1 <;> cases hy : A (ends e).2 <;> simp [h, hx, hy]
  · simp [Boundary, h]

theorem carries_change (T : LongEdgeParsimony.BinaryTree V)
    (A : V → Genome M) (f : Adjacency M) (e : Sym2 V) (he : e ∈ Edges T) :
    e ∈ Boundary T (Support A f) ↔
    f ∈ ((Adj (A (ends e).1) \ Adj (A (ends e).2)) ∪
        (Adj (A (ends e).2) \ Adj (A (ends e).1))) := by
  rw [boundary_iff _ _ _ he]
  simp only [Support, mem_filter, mem_univ, true_and, mem_union, mem_sdiff, ne_eq, eq_iff_iff]
  tauto

theorem breakpoint_sum (T : LongEdgeParsimony.BinaryTree V) (A : V → Genome M) :
    (∑ f : Adjacency M, (Boundary T (Support A f)).card) = 2 * BCost T A := by
  have hs (f : Adjacency M) :
      (Boundary T (Support A f)).card =
        ∑ e ∈ Edges T, if e ∈ Boundary T (Support A f) then 1 else 0 := by
    rw [← card_filter, filter_mem_eq_inter, Boundary, inter_eq_right.mpr (filter_subset _ _)]
  simp_rw [hs]
  rw [sum_comm, BCost, EdgeSum, mul_sum]
  apply sum_congr rfl
  intro e he
  simp_rw [carries_change T A _ e he]
  rw [← card_filter, filter_mem_eq_inter, univ_inter, changes_bound]
  rfl

theorem inversion_sum (T : LongEdgeParsimony.BinaryTree V) (A : V → Genome M) :
    BCost T A ≤ 2 * ICost T A := by
  rw [BCost, ICost, EdgeSum, EdgeSum, mul_sum]
  exact sum_le_sum fun _ _ => breakpoint_le_inversion _ _

theorem bit_sum (T : LongEdgeParsimony.BinaryTree V) (X : V → Bits b) :
    ∑ e ∈ Edges T, (changes (X (ends e).1) (X (ends e).2)).card =
    ∑ i, BitsCost T (fun v => X v i) := by
  simp only [changes, BitsCost, bits_boundary, card_filter]
  rw [sum_comm]

end LongEdgeParsimonyProof
