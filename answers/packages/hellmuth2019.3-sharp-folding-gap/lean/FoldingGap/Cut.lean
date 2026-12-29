module

public import FoldingGap.ClusterDefs
public import FoldingGap.Support

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

namespace Gene

variable {I S : Type} {T : Gene I S} {i j : I} {a b : S} [Fintype S]

theorem Good.deep (ok : T.Good) (path : T.under i j) : T.tick i ≤ T.tick j := by
  induction path with
  | refl => exact le_rfl
  | tail _ e h => exact h.trans (ok.increasing _ _ e).le

theorem Good.unstep (ok : T.Good) {k : I} (e : j ∈ T.branch k)
    (p : T.under i j) : i = j ∨ T.under i k := by
  cases p with
  | refl => exact .inl rfl
  | tail q f => exact .inr (ok.unique f e ▸ q)

theorem Good.visible (ok : T.Good) (p : T.under i j) (m : T.Mixed j) : T.Mixed i := by
  induction p with
  | refl => exact m
  | tail _ e ih => exact ih (ok.up e m)

theorem Good.exposed_ancestor (ok : T.Good) {j : I} (live : ¬T.Mixed j) (h : a ∈ T.colors j) :
    ∃ p : T.Core, T.port p a ∧ T.under p.val j := by
  obtain ⟨x,hx⟩ := ok.single live
  have e := mem_singleton.mp (show a ∈ ({x} : Finset S) by rwa [← hx])
  subst x
  obtain ⟨k,p,_⟩ := ok.parent j (fun e => live (e.symm ▸ ok.root))
  by_cases mk : T.Mixed k
  · exact ⟨⟨k,mk⟩,.inr ⟨j,p,hx⟩,Relation.ReflTransGen.single p⟩
  obtain ⟨r,u,v⟩ := ok.exposed_ancestor mk (ok.subset p h)
  exact ⟨r,u,v.tail p⟩
termination_by T.tick j
decreasing_by exact ok.increasing _ _ p

theorem Good.site_hits (ok : T.Good) (p : T.port i a) : a ∈ T.colors i := by
  rcases p with h|⟨j,e,h⟩
  · exact (ok.support _ _).mpr (.inl h)
  · exact ok.subset e (by simp [h])

theorem Good.climb (ok : T.Good) (p : T.under i j) : T.colors j ⊆ T.colors i := by
  induction p with
  | refl => exact Subset.rfl
  | tail _ e ih => exact (ok.subset e).trans ih

theorem Good.comparable (ok : T.Good) {x y z : I} (p : T.under x z) (q : T.under y z) :
    T.under x y ∨ T.under y x := by
  induction p generalizing y with
  | refl => exact .inr q
  | tail r g ih =>
    rcases ok.unstep g q with rfl | q
    · exact .inl (r.tail g)
    · exact ih q

variable [Fintype I]

theorem Good.outside_sites (ok : T.Good) (live : T.Mixed i) :
    T.outside i a ↔ ∃ j : T.Core, T.port j a ∧ ¬T.under i j.val := by
  constructor
  · rintro ⟨j,h,miss⟩
    by_cases m : T.Mixed j
    · exact ⟨⟨j,m⟩,.inl h,miss⟩
    obtain ⟨k,u,v⟩ := ok.exposed_ancestor m ((ok.support j a).mpr (.inl h))
    exact ⟨k,u,fun p => miss (p.trans v)⟩
  · rintro ⟨j,p,miss⟩
    rcases p with h | ⟨k,e,h⟩
    · exact ⟨j,h,miss⟩
    obtain ⟨v,q,t⟩ := ok.occurs (show a ∈ T.colors k by simp [h])
    refine ⟨v,t,?_⟩
    intro u
    rcases ok.comparable u q with x|x
    · rcases ok.unstep e x with rfl|l
      · exact single_pure h live
      · exact miss l
    · exact single_pure h (ok.visible x live)

theorem Good.triple_of_informative (ok : T.Good) {c : S}
    (h : T.informative a b c) : T.triple a b c := by
  obtain ⟨q,i,_,j,e,x,y,r⟩ := h
  refine ⟨q,j,x,y,?_⟩
  have ne : ¬T.under j i := fun p => (ok.increasing i j e).not_ge (ok.deep p)
  rcases r with m | ⟨k,f,d,cov⟩
  · exact ⟨i,m,ne⟩
  obtain ⟨v,u,t⟩ := ok.occurs cov
  refine ⟨v,t,?_⟩
  intro p
  clear t
  rcases ok.comparable p u with l|l
  · exact ((ok.unstep f l).elim d ne)
  · exact ((ok.unstep e l).elim (Ne.symm d) (fun p => (ok.increasing i k f).not_ge (ok.deep p)))


end Gene

end FoldingGap
