module

public import FoldingGap.CutLift

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

namespace Gene

variable {I S : Type} {T : Gene I S} {i j : I} {a b : S} [Fintype S]

variable [Fintype I]

theorem Good.starts (ok : T.Good) {z : T.Code} {F : T.Code → Prop}
    (s : Side T.network z F) (ne : a ≠ b) (x : F (.tip a)) (y : F (.tip b)) :
    ∃ i : T.Core, z = .node i := by
  obtain ⟨v,t,r⟩ := ok.valid.multi.internal_below (s.selected ok.valid.multi x) (s.selected ok.valid.multi y) ne
  obtain ⟨j,rfl⟩ := (ok.tree_iff _).mp t
  have h := reach_rank ok.valid r
  have high := T.tick_le j.val
  cases z with
  | plant => exact (s.stem s.start).elim
  | node i => exact ⟨i,rfl⟩
  | _ => simp only [network,height] at h; omega

theorem Good.cluster_iff (ok : T.Good) (C : Finset S) (nontrivial : 2 ≤ C.card) :
    Cluster T.network C ↔
      ∃ i, C ⊆ T.colors i ∧ ∀ a, a ∉ C → T.outside i a := by
  constructor
  · rintro ⟨z,F,s,m⟩
    obtain ⟨x,hx,y,hy,d⟩ := one_lt_card.mp nontrivial
    obtain ⟨i,rfl⟩ := ok.starts s d ((m x).mpr hx) ((m y).mpr hy)
    refine ⟨i.val,?_,?_⟩
    · intro a p
      obtain ⟨j,e,h⟩ := ok.leaf_side s a
      exact ok.climb (h.mp ((m a).mpr p)) (ok.site_hits e)
    · intro a p
      obtain ⟨j,e,h⟩ := ok.leaf_side s a
      exact (ok.outside_sites i.property).mpr ⟨j,e,fun q => p ((m a).mp (h.mpr q))⟩
  · rintro ⟨i,below,extra⟩
    let j : T.Core := ⟨i,nontrivial.trans (card_le_card below)⟩
    exact ⟨_,_,ok.tint_side j C below extra,fun _ => Iff.rfl⟩

theorem Good.shows_iff (ok : T.Good) (a b c : S) :
    Shows T.network a b c ↔ T.triple a b c := by
  refine and_congr_right fun d => ?_
  constructor
  · rintro ⟨z,F,s,x,y,h⟩
    obtain ⟨i,rfl⟩ := ok.starts s d.1 x y
    have inside (a : S) (p : F (T.network.leaf a)) : a ∈ T.colors i := by
      obtain ⟨j,e,g⟩ := ok.leaf_side s a
      exact ok.climb (g.mp p) (ok.site_hits e)
    obtain ⟨j,e,g⟩ := ok.leaf_side s c
    exact ⟨i,inside a x,inside b y,(ok.outside_sites i.property).mpr ⟨j,e,mt g.mpr h⟩⟩
  · rintro ⟨i,x,y,h⟩
    let C := (T.colors i).erase c
    have extra (a : S) (p : a ∉ C) : T.outside i a := by
      by_cases q : a = c
      · exact q.symm ▸ h
      · obtain ⟨j,e,m⟩ := ok.occurs (show a ∈ T.colors T.root by rw [ok.top]; simp)
        exact ⟨j,m,fun r => p (mem_erase.mpr ⟨q,ok.colors_iff.mpr ⟨j,r,m⟩⟩)⟩
    let j : T.Core := ⟨i,one_lt_card.mpr ⟨a,x,b,y,d.1⟩⟩
    exact ⟨_,_,ok.tint_side j C (erase_subset _ _) extra,
      mem_erase.mpr ⟨d.2.1,x⟩,mem_erase.mpr ⟨d.2.2,y⟩,notMem_erase _ _⟩

theorem Good.covers (ok : T.Good) : Covers T T.network :=
  fun a b c h => (ok.shows_iff a b c).mpr (ok.triple_of_informative h)


end Gene

end FoldingGap
