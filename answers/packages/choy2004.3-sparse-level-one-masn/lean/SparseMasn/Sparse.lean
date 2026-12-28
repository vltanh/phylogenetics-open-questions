module

public import SparseMasn.Support

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace SparseMasn

variable {n v w : ℕ} {N : Network n v}


variable {M : Network n w} {G : Grammar n v} {H : Grammar n w}
    {u a b : State v} {z c d : State w} {T U : Tree n} {i : Fin n}


def transcript (G : Grammar n v) (H : Grammar n w) : SparseRows n v w where
  row u := (univ.filter (CommonLabel G H u)).toList
  value := optimum G H

theorem transcript_correct (vn : N.Valid) (ng : G.Represents N) (mh : H.Represents M) :
    (transcript G H).Correct G H := by
  have h := best_exists vn ng H
  refine ⟨fun _ => nodup_toList _,?_,?_,fun u z _ => h.fixed ng.closed mh.closed u z⟩
  · simp [transcript]
  · intro u z k
    apply Nat.eq_zero_of_not_pos
    intro p
    apply k
    simpa [transcript] using (h.positive ng.closed mh.closed).mp p

variable {P : SparseRows n v w}

theorem entry_count (p : P.Correct G H) :
    ∑ u, (P.row u).length = supportSize G H := by
  unfold supportSize
  conv_rhs => rw [card_filter,← univ_product_univ,sum_product]
  apply sum_congr rfl
  intro u _
  have e : (P.row u).toFinset = univ.filter (CommonLabel G H u) := by
    ext; simp [p.2.1 u]
  rw [← List.toFinset_card_of_nodup (p.1 u),e,card_filter]

theorem reverse_bound (vn : N.Valid) (ng : G.Represents N) (u : State v) :
    #(univ.filter (fun a : State v => u ∈ G.descend a)) ≤ 4 := by
  have su : univ.filter (fun a : State v => u ∈ G.descend a) ⊆
      N.parents u.1 ×ˢ (univ : Finset Bool) :=
    fun _ h => mem_product.mpr
      ⟨Network.mem_par.mpr (ng.2.2.2.1 _ _ (mem_filter.mp h).2),mem_univ _⟩
  have c := card_le_card su
  simp only [card_product,card_univ,Fintype.card_bool] at c
  have t := Network.parents_le vn u.1
  omega

theorem load_bound (vn : N.Valid) (ng : G.Represents N)
    (nd : ∀ u, (G.descend u).Nodup) (cost : State v → ℕ) :
    ∑ u, ((G.descend u).map cost).sum ≤ 4 * ∑ u, cost u := by
  have eq : ∀ u, ((G.descend u).map cost).sum =
      ∑ a, if a ∈ G.descend u then cost a else 0 := by
    intro u
    have t : (G.descend u).toFinset = univ.filter (fun a => a ∈ G.descend u) := by
      ext; simp
    rw [← List.sum_toFinset cost (nd u), t,sum_filter]
  simp only [eq]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro a _
  rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id]
  exact Nat.mul_le_mul_right _ (reverse_bound vn ng a)

theorem visit_bound (vm : M.Valid) (mh : H.Represents M) (p : P.Correct G H) :
    ∑ u, ((P.row u).map (fun z =>
      #(univ.filter (fun b : State w => z ∈ H.descend b)))).sum ≤ 4 * supportSize G H := by
  rw [← entry_count p,mul_sum]
  apply sum_le_sum
  intro u _
  rw [← List.sum_toFinset _ (p.1 u),← List.toFinset_card_of_nodup (p.1 u)]
  exact le_trans (sum_le_sum (s := (P.row u).toFinset) (fun z _ => reverse_bound vm mh z))
    (by simp [Nat.mul_comm])

theorem sparse_cost (vn : N.Valid) (vm : M.Valid) (ln : N.BlockLevelOne) (lm : M.BlockLevelOne)
    (ng : G.Represents N) (mh : H.Represents M) (p : P.Correct G H)
    (nd : ∀ u, (G.descend u).Nodup) :
    P.charges G H ≤ 9 * (n + supportSize G H) ∧ P.storage ≤ 9 * (n + supportSize G H) := by
  have l := load_bound vn ng nd (fun u => (P.row u).length)
  have r := visit_bound vm mh p
  have a := entry_count p
  have b := Network.size_bound vn ln
  have c := Network.size_bound vm lm
  unfold SparseRows.charges SparseRows.storage
  simp only [sum_add_distrib]
  omega

end SparseMasn
