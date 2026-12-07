module

public import AMARadius.Defs

set_option autoImplicit false

@[expose] public section

namespace AMARadius

open scoped BigOperators

theorem expectedTriangle {C : Type*} [Fintype C] {L : C → Type*} [∀ c, Fintype (L c)]
    (p : (c : C) → L c → ℝ) (a b : Labeling L)
    (hNonneg : ∀ c z, 0 ≤ p c z) (hNorm : ∀ c, (∑ z, p c z) = 1) :
    (distance a b : ℝ) ≤ risk p a + risk p b := by
  classical
  have hdist : (distance a b : ℝ) = ∑ c, if a c ≠ b c then (1 : ℝ) else 0 := by
    unfold distance changed
    rw [Finset.card_filter]
    push_cast
    norm_num
  rw [hdist, risk, risk, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro c _
  have hp (w : L c) : p c w ≤ 1 := by
    rw [← hNorm c]
    exact Finset.single_le_sum (fun z _ => hNonneg c z) (Finset.mem_univ w)
  by_cases he : a c = b c
  · rw [ite_eq_right (not_not.mpr he)]
    linarith [hp (a c),hp (b c)]
  · rw [ite_eq_left he]
    have hm : p c (a c) + p c (b c) ≤ 1 := by
      rw [← hNorm c, ← Finset.sum_pair he]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun z _ _ => hNonneg c z)
    linarith

theorem riskDifference {C : Type*} [Fintype C] {L : C → Type*}
    (p : (c : C) → L c → ℝ) (a b : Labeling L) :
    risk p b - risk p a = ∑ c ∈ changed a b, (p c (a c) - p c (b c)) := by
  classical
  unfold risk changed
  rw [← Finset.sum_sub_distrib,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro c _
  by_cases he : a c = b c
  · simp [he]
  · rw [ite_eq_left he]
    ring

private theorem prefix_sum_le_sublist {x y : List ℝ} (sub : x.Sublist y)
    (hs : y.Pairwise fun a b => a ≤ b) : (y.take x.length).sum ≤ x.sum := by
  induction sub with
  | slnil => simp
  | @cons x y a sub ih =>
    obtain ⟨hmin, hs⟩ := List.pairwise_cons.mp hs
    have bound := ih hs
    by_cases hex : x = []
    · simp [hex]
    obtain ⟨z,t,rfl⟩ := List.exists_cons_of_ne_nil hex
    have ht : t.length < y.length := by
      have := sub.length_le
      simp only [List.length_cons] at this
      omega
    have hl : a ≤ y[t.length] := hmin _ (List.getElem_mem ht)
    apply le_trans _ bound
    simp only [List.length_cons, List.take_succ_cons,List.sum_cons]
    rw [List.take_succ_eq_append_getElem ht,List.sum_append,List.sum_singleton]
    linarith
  | @cons_cons x y a sub ih =>
    simp only [List.length_cons, List.take_succ_cons,List.sum_cons]
    exact add_le_add_right (ih (List.pairwise_cons.mp hs).2) a

theorem smallestMarginSum {C : Type*} [Fintype C]
    (margin : C → ℝ) (ordered : List ℝ) (s : Finset C)
    (hSorted : ordered.Pairwise (fun a b => a ≤ b))
    (hAll : ordered.Perm ((Finset.univ.toList : List C).map margin)) :
    (ordered.take s.card).sum ≤ ∑ c ∈ s, margin c := by
  classical
  have hsub : List.Subperm s.toList (Finset.univ : Finset C).toList :=
    (Finset.nodup_toList s).subperm (by
      intro c _
      simp)
  obtain ⟨chosen,hp,hchosen⟩ := hsub
  have hmap : List.Subperm (s.toList.map margin) ((Finset.univ : Finset C).toList.map margin) :=
    ⟨chosen.map margin,hp.map _,hchosen.map _⟩
  obtain ⟨subset,hsperm,hsublist⟩ := hmap.trans hAll.symm.subperm
  have hcard : subset.length = s.card := by
    rw [hsperm.length_eq]
    simp
  have h := prefix_sum_le_sublist hsublist hSorted
  rw [hcard,hsperm.sum_eq] at h
  change (ordered.take s.card).sum ≤
    (↑(s.val.toList.map margin) : Multiset ℝ).sum at h
  rw [← Multiset.map_coe, Multiset.coe_toList] at h
  exact h

/-- Lower bounds from the triangle inequality and posterior margins at fixed distance. -/
theorem loss_lower_at_distance {C : Type*} [Fintype C] {L : C → Type*} [∀ c, Fintype (L c)]
    (p : (c : C) → L c → ℝ) (a b : Labeling L) (margin : C → ℝ) (ordered : List ℝ)
    (hNonneg : ∀ c z, 0 ≤ p c z) (hNorm : ∀ c, (∑ z, p c z) = 1)
    (hMargin : ∀ c z, z ≠ a c → margin c ≤ p c (a c) - p c z)
    (hSorted : ordered.Pairwise (fun x y => x ≤ y))
    (hAll : ordered.Perm ((Finset.univ.toList : List C).map margin)) :
    max ((distance a b : ℝ) - risk p a)
      (risk p a + (ordered.take (distance a b)).sum) ≤ risk p b := by
  classical
  apply max_le
  · have h := expectedTriangle p a b hNonneg hNorm
    linarith
  · have hs := smallestMarginSum margin ordered (changed a b) hSorted hAll
    have hsum := Finset.sum_le_sum (s := changed a b) (fun c hc =>
      hMargin c (b c) (Ne.symm (Finset.mem_filter.mp hc).2))
    have h := hs.trans hsum
    rw [← riskDifference p a b] at h
    change risk p a + (ordered.take (changed a b).card).sum ≤ risk p b
    linarith

theorem marginRadius {C : Type*} [Fintype C] {L : C → Type*} [∀ c, Fintype (L c)]
    (p : (c : C) → L c → ℝ) (a b : Labeling L) (margin : C → ℝ) (ordered : List ℝ)
    (hNonneg : ∀ c z, 0 ≤ p c z) (hNorm : ∀ c, (∑ z, p c z) = 1)
    (hMargin : ∀ c z, z ≠ a c → margin c ≤ p c (a c) - p c z)
    (hSorted : ordered.Pairwise (fun x y => x ≤ y))
    (hAll : ordered.Perm ((Finset.univ.toList : List C).map margin))
    (hBetter : risk p b ≤ risk p a) :
    (distance a b : ℝ) ≤ 2 * risk p a ∧ (ordered.take (distance a b)).sum ≤ 0 := by
  have h := loss_lower_at_distance p a b margin ordered hNonneg hNorm hMargin hSorted hAll
  refine ⟨?_,?_⟩
  · have ht := le_of_max_le_left h
    linarith
  · have ht := le_of_max_le_right h
    linarith

theorem insideOutsideCertificate {X : Type*} (loss : X → ℝ) (inside : X → Prop)
    (lowerIn lowerOut : ℝ) (hIn : ∀ x, inside x → lowerIn ≤ loss x)
    (hOut : ∀ x, ¬ inside x → lowerOut ≤ loss x) :
    ∀ x, min lowerIn lowerOut ≤ loss x := by
  classical
  intro x
  by_cases h : inside x
  · exact (min_le_left _ _).trans (hIn x h)
  · exact (min_le_right _ _).trans (hOut x h)

theorem suffixAdmissible {E : Type*} [Fintype E] {P : E → Type*}
    (spend : (e : E) → P e → ℕ) (loss : (e : E) → P e → ℝ)
    (budget : ℕ) (h actualLoss : ℝ) (q : Labeling P)
    (hLower : LowerFor spend loss budget h)
    (hBudget : (∑ e, spend e (q e)) ≤ budget)
    (hLoss : actualLoss = ∑ e, loss e (q e)) :
    h ≤ actualLoss := by
  rw [hLoss]
  exact hLower q hBudget

theorem suffixConsistent {E : Type*} [Fintype E] {P Q : E → Type*}
    (spend : (e : E) → P e → ℕ) (loss : (e : E) → P e → ℝ)
    (tailSpend : (e : E) → Q e → ℕ) (tailLoss : (e : E) → Q e → ℝ)
    (prepend : (e : E) → Q e → P e) (stepSpend : E → ℕ) (stepLoss : E → ℝ)
    (budget : ℕ) (h h' : ℝ) (tail : Labeling Q)
    (hLower : LowerFor spend loss budget h)
    (hBudget : (∑ e, stepSpend e) + (∑ e, tailSpend e (tail e)) ≤ budget)
    (hChild : h' = ∑ e, tailLoss e (tail e))
    (hAddSpend : ∀ e q, spend e (prepend e q) = stepSpend e + tailSpend e q)
    (hAddLoss : ∀ e q, loss e (prepend e q) = stepLoss e + tailLoss e q) :
    h ≤ (∑ e, stepLoss e) + h' := by
  let choices := fun e => prepend e (tail e)
  have hFeasible : (∑ e, spend e (choices e)) ≤ budget := by
    simp only [choices,hAddSpend,Finset.sum_add_distrib]
    exact hBudget
  calc
    h ≤ ∑ e, loss e (choices e) := hLower choices hFeasible
    _ = _ := by simp only [choices,hAddLoss,Finset.sum_add_distrib,hChild]

end AMARadius
