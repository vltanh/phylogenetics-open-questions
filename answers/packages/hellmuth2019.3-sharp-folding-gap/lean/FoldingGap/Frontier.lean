module

public import FoldingGap.OtherDisplays

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

namespace Figure

theorem wide_cost : costs wide = ⟨3,3,3,12,14,3⟩ := by
  have h : hybrids wide = 3 := by
    unfold hybrids
    rw [filter_congr (fun i _ => show Hybrid wide i ↔ 2 ≤ (wide.parents i).length from Iff.rfl)]
    decide
  have t : trees wide = 3 := by
    unfold trees
    rw [filter_congr
      (fun i _ => show TreePoint wide i ↔ 2 ≤ (wide.children i).length from Iff.rfl)]
    decide
  have l := Valid.upper_level wide
  have f := wide_valid.multi.sample_count (separate_positions wide_valid.multi wide_display)
  rw [show Fintype.card Tax = 5 by decide] at f
  have v : Fintype.card WidePt = 12 := by decide
  have r : excess wide = 3 := by unfold excess; decide
  have e := wide_valid.total_arcs
  simp only [costs,Costs.mk.injEq]
  omega

theorem thin_cost : costs thin = ⟨7,7,2,15,21,7⟩ := by
  have h : hybrids thin = 7 := by
    unfold hybrids
    rw [filter_congr (fun i _ => show Hybrid thin i ↔ 2 ≤ (thin.parents i).length from Iff.rfl)]
    decide
  have t : trees thin = 2 := by
    unfold trees
    rw [filter_congr
      (fun i _ => show TreePoint thin i ↔ 2 ≤ (thin.children i).length from Iff.rfl)]
    decide
  have l := Valid.upper_level thin
  have f := tiny_level thin_multi t.le ⟨_,thin_fit⟩ (fun a b c h => thin_display a b c h.1)
  have v : Fintype.card ThinPt = 15 := by decide
  have r : excess thin = 7 := by unfold excess; decide
  have e := Valid.counted_arcs thin_multi
  simp only [costs,Costs.mk.injEq]
  omega

variable {V : Type} [Fintype V] {N : Graph V Tax}

theorem small_exception (ok : Multi N) (recn : Reconciles input N) (few : trees N ≤ 2) :
    ¬Valid N ∧ ¬Terminal N := by
  refine ⟨fun simple => ?_,fun term => ?_⟩
  · have eq := lower simple recn
    rw [host_cost] at eq
    exact (by decide : ¬(3:ℕ) ≤ 2) (eq.2.2.1.trans few)
  obtain ⟨u,v,z,_,_,_,h,_,p,_,t,_⟩ := split_frame ok few recn
  obtain ⟨a,e⟩ := term u h
  rcases p.cases_head with rfl|⟨w,g,y⟩
  · exact ok.branch_free h t
  rw [Arc,e,List.mem_singleton] at g
  subst w
  rcases y.cases_head with rfl|⟨_,m,_⟩
  · simp [TreePoint,ok.leaf_children] at t
  · simp [Arc,ok.leaf_children] at m

theorem alternatives (ok : Multi N) (recn : Reconciles input N) (c : Covers input N) :
    costs input.network ≤ costs N ∨ costs wide ≤ costs N ∨
      (¬Valid N ∧ ¬Terminal N ∧ costs thin ≤ costs N) := by
  have force := require_two ok c
  have sum := ok.sample_count (separate_positions ok c)
  have l := Valid.upper_level N
  have h := Valid.mass N
  have v := Valid.counted_vertices ok
  have e := Valid.counted_arcs ok
  rw [show Fintype.card Tax = 5 by decide] at sum v
  rw [fold_cost,wide_cost,thin_cost]
  by_cases few : trees N ≤ 2
  · have rare := small_exception ok recn few
    have large := tiny_level ok few recn c
    have low := (parallel_bound ok recn)
    rw [host_cost] at low
    have two : 2 ≤ trees N :=
      low.elim (fun p => (show 2 ≤ 3 by decide).trans p.2.2.1) (fun p => p.2.2.1)
    right
    right
    refine ⟨rare.1,rare.2,?_⟩
    change 7 ≤ _ ∧ 7 ≤ _ ∧ 2 ≤ _ ∧ 15 ≤ _ ∧ 21 ≤ _ ∧ 7 ≤ _
    dsimp [costs]
    omega
  by_cases big : 4 ≤ trees N
  · left
    change 2 ≤ _ ∧ 2 ≤ _ ∧ 4 ≤ _ ∧ 12 ≤ _ ∧ 13 ≤ _ ∧ 2 ≤ _
    dsimp [costs]
    omega
  right
  left
  change 3 ≤ _ ∧ 3 ≤ _ ∧ 3 ≤ _ ∧ 12 ≤ _ ∧ 14 ≤ _ ∧ 3 ≤ _
  dsimp [costs]
  omega

theorem display_frontier :
    Valid wide ∧ Terminal wide ∧ Reconciles input wide ∧ Covers input wide ∧
      costs wide = ⟨3,3,3,12,14,3⟩ ∧ Multi thin ∧ Reconciles input thin ∧ Covers input thin ∧
      costs thin = ⟨7,7,2,15,21,7⟩ ∧
      ∀ (W : Type) [Fintype W] (M : Graph W Tax), Multi M → Reconciles input M → Covers input M →
        costs input.network ≤ costs M ∨ costs wide ≤ costs M ∨
          (¬Valid M ∧ ¬Terminal M ∧ costs thin ≤ costs M) :=
  ⟨wide_valid,wide_terminal,⟨_,wide_fit⟩,wide_display,wide_cost,thin_multi,⟨_,thin_fit⟩,
   fun a b c h => thin_display a b c h.1,thin_cost,fun _ _ _ => alternatives⟩

end Figure

end FoldingGap
