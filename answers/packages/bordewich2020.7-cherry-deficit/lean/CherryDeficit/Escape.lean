module
public import CherryDeficit.Rows
@[expose] public noncomputable section
namespace CherryDeficit
open List CherryDeficit.Tree
variable {ι : Type} [Fintype ι] {D : Diagram} {E : ι → ι → Prop}

theorem pendants_mem (s : List ι) (x) :
    x ∈ labels (pendants s) ↔ x = 1 ∨ ∃ i ∈ s, x = left i ∨ x = right i := by
  induction s with
  | nil => simp [pendants,labels]
  | cons i s ih =>
    simp only [pendants,labels,pairTree,mem_append,ih,mem_cons]
    grind

theorem base_labels (x) :
    x ∈ labels (pendants (indices ι)) ↔ x ∈ taxa ι ∧ x ≠ 0 := by
  simp [pendants_mem,taxa]
  grind [l0,r0]

def exposed (D : Diagram) (i : ι) :=
  D.order.idxOf 0 < D.order.idxOf (first D.order i) ∧
  anchor D.order (pendants (indices ι)) ≠ left i ∧
  anchor D.order (pendants (indices ι)) ≠ right i

theorem first_before (h : Valid (taxa ι) D) (test : displayTest E D) (i : ι)
    (lt : ¬ D.order.idxOf 0 < D.order.idxOf (first D.order i)) :
    0 ∈ D.slots (first D.order i) := by
  have a := (test.2.1 i).1.parts.1 _ ((valid_mem h).mpr (first_tax D.order i))
  apply a.subset
  simp only [joined,row_fork,arc,anchor_leaf]
  change ¬ D.order.idxOf 0 < D.order.idxOf (anchor D.order (pairTree i)) at lt
  simp [lt,first]

theorem exposed_once (h : Valid (taxa ι) D) (test : displayTest E D)
    {i} (good : exposed D (ι:=ι) i) {v} (hv : v = left i ∨ v = right i) :
    (D.slots 0).count v ≤ 1 := by
  have t : v ∈ taxa ι ∧ v ≠ 0 := by rcases hv with rfl|rfl <;> simp
  have neq : v ≠ anchor D.order (pendants (indices ι)) := by
    rcases hv with rfl|rfl
    · exact Ne.symm good.2.1
    exact Ne.symm good.2.2
  have m (x) (a : x ∈ labels (pendants (indices ι))) :=
    (valid_mem h).mpr ((base_labels x).mp a).1
  obtain ⟨u,w⟩ := incoming _ _ m ((base_labels v).mpr t) neq
  have z := (base_labels u).mp (row_mem w).1
  exact two_donors h (zero_mem _) z.1 z.2 ((test.1.parts.2 u ((valid_mem h).mpr z.1)).subset w)

theorem exposed_copy {G : ι → ι → Prop} (h : Valid (taxa (Copy ι)) D)
    (test : displayTest (parallel G) D) : ∃ k : Fin 4, ∀ i : ι, exposed D (k,i) := by
  classical
  let bad := (taxa (Copy ι)).filter fun u => 0 ∈ D.slots u
  have cap : bad.card ≤ 2 := by
    calc
      bad.card = ∑ _ ∈ bad, 1 := by simp
      _ ≤ ∑ u ∈ bad, (D.slots u).count 0 := Finset.sum_le_sum fun u hu =>
        count_pos_iff.mpr (Finset.mem_filter.mp hu).2
      _ ≤ ∑ u ∈ taxa (Copy ι), (D.slots u).count 0 :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset ..)
      _ ≤ 2 := budget h (zero_mem _)
  let a := anchor D.order (pendants (indices (Copy ι)))
  let S := Finset.univ.filter fun i : Copy ι => a = left i ∨ a = right i
  have one : S.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    rcases hi' with e|e <;> rcases hj' with g|g
    · exact l_inj (e.symm.trans g)
    · exact (lr _ _ (e.symm.trans g)).elim
    · exact (rl _ _ (e.symm.trans g)).elim
    exact r_inj (e.symm.trans g)
  let B := Finset.univ.filter fun i : Copy ι => first D.order i ∈ bad
  have cnt : B.card ≤ bad.card := Finset.card_le_card_of_injOn (first D.order)
    (fun _ h => (Finset.mem_filter.mp h).2) (first_inj _).injOn
  have small : ((S ∪ B).image Prod.fst).card < (Finset.univ : Finset (Fin 4)).card := by
    have := Finset.card_image_le (f:=Prod.fst) (s:=S ∪ B)
    have := Finset.card_union_le S B
    rw [Finset.card_univ,Fintype.card_fin]; omega
  obtain ⟨k,_,hk⟩ := Finset.not_subset.mp (fun le => small.not_ge (Finset.card_le_card le))
  refine ⟨k,fun i => ?_⟩
  have miss : (k,i) ∉ S ∪ B := fun m => hk (Finset.mem_image.mpr ⟨_,m,rfl⟩)
  have missS : (k,i) ∉ S := fun m => miss (Finset.mem_union_left _ m)
  have missB : (k,i) ∉ B := fun m => miss (Finset.mem_union_right _ m)
  simp only [S,Finset.mem_filter,Finset.mem_univ,true_and,not_or] at missS
  refine ⟨?_,missS⟩
  by_contra no
  exact missB (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    Finset.mem_filter.mpr ⟨first_tax ..,first_before h test _ no⟩⟩)

end CherryDeficit
