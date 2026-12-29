module

public import FoldingGap.Support

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

namespace Gene

variable {I S : Type} {T : Gene I S} {i j : I} {a b : S} [Fintype S]

variable [Fintype I]

omit [Fintype S] in
theorem site_count (T : Gene I S) (a : S) :
    T.d a = (univ.filter fun i => T.Mixed i ∧ T.port i a).card := by
  unfold d
  refine card_bij (fun i _ => i.val) ?_ (fun _ _ _ _ eq => Subtype.ext eq) ?_
  · intro i p
    exact mem_filter.mpr ⟨mem_univ _,i.property,(mem_filter.mp p).2⟩
  · intro i p
    exact ⟨⟨i,(mem_filter.mp p).2.1⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp p).2.2⟩,rfl⟩

theorem Good.count_inner (ok : T.Good) (P : I → Prop) [DecidablePred P] :
    ∑ i, ((T.branch i).filter P).card ≤ (univ.filter P).card - (if P T.root then 1 else 0) := by
  have localEq (i) : ((T.branch i).filter P).card =
      ∑ j ∈ univ.filter P, if j ∈ T.branch i then 1 else 0 := by
    rw [sum_boole,Nat.cast_id]
    congr 1
    ext j
    simp [and_comm]
  simp_rw [localEq]
  rw [sum_comm]
  have bound : ∀ j, (∑ i, if j ∈ T.branch i then 1 else 0) ≤
      if j ≠ T.root then 1 else 0 := by
    intro j
    rw [sum_boole,Nat.cast_id]
    by_cases h : j = T.root
    · subst j
      simp [ok.noParent]
    rw [ite_eq_left h]
    exact card_le_one.mpr fun _ p _ q => ok.unique (mem_filter.mp p).2 (mem_filter.mp q).2
  apply (sum_le_sum (fun j _ => bound j)).trans
  rw [sum_boole,Nat.cast_id]
  by_cases h : P T.root
  · rw [ite_eq_left h,filter_ne',card_erase_of_mem (mem_filter.mpr ⟨mem_univ _,h⟩)]
  · rw [ite_eq_right h,Nat.sub_zero]
    exact card_filter_le _ _

theorem Good.size (ok : T.Good) : Fintype.card I + 1 ≤ T.genes := by
  have sum := ok.count_inner (fun _ => True)
  simp at sum
  have all : ∑ _i : I, 2 ≤ ∑ i, ((T.branch i).card + (T.buds i).length) :=
    sum_le_sum fun i _ => ok.branching i
  rw [sum_add_distrib] at all
  simp only [sum_const,card_univ,smul_eq_mul] at all
  have pos : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨T.root⟩
  unfold genes
  omega

theorem Good.occurrence_budget (ok : T.Good) (a : S) :
    T.d a + (univ.filter fun i => T.colors i = {a}).card ≤ T.copies a := by
  let pure := fun i => T.colors i = {a}
  have budget (i) :
      (if T.Mixed i ∧ T.port i a then 1 else 0) + 2*(if pure i then 1 else 0) ≤
      (T.buds i).count a + ((T.branch i).filter pure).card := by
    by_cases h : pure i
    · have l : (T.buds i).count a = (T.buds i).length :=
        List.count_eq_length.mpr fun b hb => (mem_singleton.mp
          (show b ∈ ({a} : Finset S) from h ▸ (ok.support i b).mpr (.inl hb))).symm
      have sub : (T.branch i).filter pure = T.branch i :=
        filter_true_of_mem fun _ e => ok.pure_child h e
      rw [ite_eq_left h,ite_eq_right (fun p => single_pure h p.1),l,sub]
      have := ok.branching i
      unfold degree at this
      omega
    rw [ite_eq_right h,Nat.mul_zero,add_zero]
    split
    · rename_i p
      rcases p.2 with e|⟨j,e,eq⟩
      · exact (List.count_pos_iff.mpr e).trans_le (Nat.le_add_right _ _)
      · have pos := card_pos.mpr (show ((T.branch i).filter pure).Nonempty from
          ⟨j,mem_filter.mpr ⟨e,eq⟩⟩)
        omega
    · exact Nat.zero_le _
  have total := sum_le_sum (s := univ) (fun i _ => budget i)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_boole,sum_boole] at total
  simp only [Nat.cast_id] at total
  have upper := ok.count_inner pure
  rw [site_count]
  unfold copies
  have split : (univ.filter fun i => T.Mixed i ∧ T.port i a).card +
      2*(univ.filter pure).card ≤ T.copies a +
      ∑ i, ((T.branch i).filter pure).card := total
  have N := upper.trans (Nat.sub_le _ _)
  exact Nat.le_of_add_le_add_right (b := (univ.filter pure).card)
    (by rw [add_assoc,← two_mul];exact split.trans (Nat.add_le_add_left N _))

theorem Good.pure_many (ok : T.Good) (h : T.colors i = {a}) : 2 ≤ T.copies a := by
  have pure := card_pos.mpr
    (show (univ.filter fun j => T.colors j = {a}).Nonempty from ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
  have := ok.positive a
  have := ok.occurrence_budget a
  omega

theorem Good.bound_d (ok : T.Good) (a : S) : T.d a ≤ T.copies a :=
  le_trans (Nat.le_add_right _ _) (ok.occurrence_budget a)

omit [Fintype I] in
theorem list_sum (l : List S) : ∑ a : S, l.count a = l.length := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.count_cons,beq_iff_eq,sum_add_distrib,ih,List.length_cons]
    simp

theorem total_copies (T : Gene I S) : ∑ a, T.copies a = T.genes := by
  unfold copies genes
  rw [sum_comm]
  simp_rw [list_sum]

theorem Good.bound_incidence (ok : T.Good) : T.incidence ≤ T.genes := by
  rw [← total_copies]
  exact sum_le_sum fun a _ => ok.bound_d a

end Gene

end FoldingGap
