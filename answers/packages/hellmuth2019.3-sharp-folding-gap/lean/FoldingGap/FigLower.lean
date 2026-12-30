module

public import FoldingGap.FigMap

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

namespace Figure


variable {V : Type} [Fintype V] {N : Graph V Tax} {f : Placement Id V}

omit [Fintype V] in
theorem top (fit : Fits input N f) {x : V} (h : imageOfChild input N f 0 x) :
    meets N x (f.head 2) ∧
    ∃ a b, a ≠ b ∧ Reach N x (N.leaf a) ∧ Reach N x (N.leaf b) := by
  rcases h with ⟨a,e,_⟩|⟨j,e,rfl⟩
  · have bad : input.buds 0 = [] := rfl
    simp [bad] at e
  have branch : j = 1 ∨ j = 2 ∨ j = 3 := by
    change j ∈ ({1,2,3} : Finset Id) at e
    simpa using e
  have cross : Reach N (f.head 2) (N.leaf 1) := (fit.tip 2 1 (by decide)).1
  rcases branch with rfl|rfl|rfl
  · have a := (fit.tip 1 0 (by decide)).1
    have b := (fit.tip 1 1 (by decide)).1
    exact ⟨⟨1,b,cross⟩,0,1,by decide,a,b⟩
  · exact ⟨⟨1,cross,cross⟩,1,2,by decide,cross,(fit.tip 2 2 (by decide)).1⟩
  · have d := (fit.ordered_head (fit.edge 3 4 (by decide))).trans
      (fit.tip 4 3 (by decide)).1
    have e := (fit.ordered_head (fit.edge 3 5 (by decide))).trans
      (fit.tip 5 4 (by decide)).1
    exact ⟨⟨3,d,(fit.tip 2 3 (by decide)).1⟩,3,4,by decide,d,e⟩

theorem lower (ok : Valid N) (r : Reconciles input N) : costs host ≤ costs N := by
  obtain ⟨f,fit⟩ := r
  have spec : input.spec 0 := .inl rfl
  have h := fit.star_cut ok spec (Or.inr ⟨2,by decide,rfl⟩)
    (fun _ hx => (top fit hx).1)
  have t : 3 ≤ trees N := by
    obtain ⟨x,y,hx,hy,q⟩ := fit.split _ spec
    apply ok.split_below q
    rintro u (rfl|rfl)
    · exact (top fit hx).2
    · exact (top fit hy).2
  have l := Valid.has_block N h
  have m := Valid.mass N
  have v := ok.total_vertices
  have e := ok.total_arcs
  rw [show Fintype.card Tax = 5 by decide] at v
  rw [host_cost]
  change 1 ≤ _ ∧ 1 ≤ _ ∧ 3 ≤ _ ∧ 10 ≤ _ ∧ 10 ≤ _ ∧ 1 ≤ _
  dsimp [costs]
  omega


end Figure

end FoldingGap
