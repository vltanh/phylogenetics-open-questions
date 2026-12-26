module
public import CladeTriplets.Moments
@[expose] public noncomputable section
namespace CladeTriplets
open scoped Classical
open Finset
variable {n : ℕ} {T S : Tree n} {U V A B H : Clade n} {a b c : Fin n}

def owner (T : Tree n) (V : Clade n) :=
  if V ∈ T.nodes then parent T V else cover T V

theorem unique_owner (u : U ∈ T.nodes) (p : V ∈ paths T S U) (h : ¬crosses U V) :
    owner T V = U := by
  obtain ⟨v,lt,H,j,m⟩ := mem_filter.mp p
  obtain ⟨q,l,d⟩ := child_info j
  have i := T.inhabited_nodes _ q
  have s := S.inhabited_nodes _ v
  have hv := (cover_le i v).mp m
  have k : ¬U ⊆ V := fun e => (ssubset_def.mp lt).2 ((cover_le (T.inhabited_nodes _ u) v).mpr e)
  have vu : V ⊆ U := by
    obtain ⟨x,a⟩ := i
    by_contra t
    exact h ⟨⟨x,mem_inter.mpr ⟨(ssubset_def.mp l).1 a,hv a⟩⟩,k,t⟩
  unfold owner
  split
  next r =>
    have e : H = V := by
      by_contra ne
      have w := parent_le i r (Finset.ssubset_iff_subset_ne.mpr ⟨hv,ne⟩)
      exact k (d ▸ w)
    exact e ▸ d
  next r =>
    refine Subset.antisymm ((cover_le s u).mpr vu) ?_
    have t : H ≠ cover T V := by
      intro e
      have eq : H = V := Subset.antisymm hv (e.symm ▸ sub_cover T s)
      exact r (eq ▸ q)
    have w := parent_le i (cover_node T s)
      (Finset.ssubset_iff_subset_ne.mpr ⟨hv.trans (sub_cover T s),t⟩)
    exact d ▸ w

theorem path_work_sharp (T S : Tree n) :
    (∑ U ∈ T.nodes, (paths T S U).card) ≤ edgeCount T S + S.nodes.card := by
  have bound : (∑ U ∈ T.nodes, ∑ V ∈ S.nodes, if owner T V = U then 1 else 0) ≤
      S.nodes.card := by
    rw [sum_comm]
    simp only [sum_ite_eq, sum_boole, Nat.cast_id]
    exact card_filter_le _ _
  refine le_trans ?_ (Nat.add_le_add_left bound (edgeCount T S))
  unfold edgeCount
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro U u
  rw [sum_boole,Nat.cast_id]
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro V p
  have v := (mem_filter.mp p).1
  by_cases h : crosses U V
  · exact mem_union.mpr (.inl (mem_filter.mpr ⟨v,h⟩))
  exact mem_union.mpr (.inr (mem_filter.mpr ⟨v,unique_owner u p h⟩))

theorem path_work (T S : Tree n) :
    (∑ U ∈ T.nodes, (paths T S U).card) ≤ edgeCount T S + 2*S.nodes.card :=
  (path_work_sharp T S).trans (by omega)

end CladeTriplets
