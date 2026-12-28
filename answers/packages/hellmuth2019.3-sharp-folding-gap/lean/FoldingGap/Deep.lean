module

public import FoldingGap.Star

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

variable {V I S : Type} {T : Gene I S} {N : Graph V S} {f : Placement I V}
variable [Fintype I] [Fintype S]

theorem Fits.has_color (g : T.Good) (fit : Fits T N f) {j : I} {a : S} (h : a ∈ T.colors j) :
    Reach N (f.head j) (N.leaf a) := by
  obtain ⟨k,p,b⟩ := g.occurs h
  have path : Reach N (f.head j) (f.head k) := by
    clear b
    induction p with
    | refl => exact .refl
    | tail _ e ih => exact ih.trans (fit.ordered_head (fit.edge _ _ e))
  exact path.trans (fit.tip _ _ b).1

variable [Fintype V]

theorem Multi.depth (ok : Multi N) (g : T.Good) (well : T.well) {m : Mode} (pos : Necessary m T)
    (fit : Fits T N f) : 2 ≤ trees N := by
  obtain ⟨i,sp,j,e,m⟩ := g.force_depth well pos
  obtain ⟨a,x,b,y,d⟩ := one_lt_card.mp m
  obtain ⟨z,t,r⟩ := ok.internal_below (fit.has_color g x) (fit.has_color g y) d
  obtain ⟨_,_,_,_,u,v,l,k,ne,_⟩ := fit.split _ sp
  have h := (fit.ordered_strict ok (fit.edge _ _ e) sp).trans_le (ok.ordered r)
  exact one_lt_card.mpr ⟨f.head i,mem_filter.mpr ⟨mem_univ _,ok.diversion l k ne⟩,z,
    mem_filter.mpr ⟨mem_univ _,t⟩,fun eq => h.ne (congrArg _ eq)⟩

theorem Multi.floor (ok : Multi N) (g : T.Good) (well : T.well) (p : Bool)
    {m : Mode} (yes : p = true → Necessary m T) (q : Admits m T N) :
    floorCost (Fintype.card S) p ≤ costs N := by
  have v := Valid.counted_vertices ok
  have e := Valid.counted_arcs ok
  have h := Valid.mass N
  have t : 1 ≤ trees N := card_pos.mpr ⟨N.top,mem_filter.mpr ⟨mem_univ _,ok.top_branches⟩⟩
  cases p
  · change 0 ≤ _ ∧ 0 ≤ _ ∧ 1 ≤ _ ∧ _ + 2 ≤ _ ∧ _ + 1 ≤ _ ∧ 0 ≤ _
    dsimp [costs,floorCost]
    omega
  · have pos := yes rfl _ N q
    have l := Valid.has_block N pos
    have o := ok.depth g well (yes rfl) q.2.1.choose_spec
    change 1 ≤ _ ∧ 1 ≤ _ ∧ 2 ≤ _ ∧ _ + 4 ≤ _ ∧ _ + 4 ≤ _ ∧ 1 ≤ _
    dsimp [costs,floorCost]
    omega

end FoldingGap
