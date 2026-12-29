module

public import RFOrder.ReconDefs
public import RFOrder.Metric

@[expose] public section

namespace RFOrder

open Finset Relation
open scoped Classical

theorem local_sets {V L : Type} [Fintype V] [Fintype L]
    (G : Net V L) (c : V → Finset L) : Realizes G c ↔ c = cl G := by
  constructor
  · intro h
    funext v
    ext i
    simp only [cl,mem_filter,mem_univ,true_and]
    induction v using (measure (size G)).wf.induction with
    | h v ih =>
      rw [h]
      constructor
      · rintro (rfl|⟨u,a,e⟩)
        · exact .refl
        · exact ReflTransGen.head a ((ih u (smaller G v u (.single a) (G.proper v u a))).mp e)
      · intro p
        rcases p.cases_head with e|⟨u,a,f⟩
        · exact .inl e
        · exact .inr ⟨u,a,(ih u (smaller G v u (.single a) (G.proper v u a))).mpr f⟩
  · rintro rfl v i
    simp only [cl,mem_filter,mem_univ,true_and]
    constructor
    · exact fun p => p.cases_head
    · rintro (rfl|⟨u,a,e⟩)
      · exact .refl
      · exact ReflTransGen.head a e

theorem local_criterion {V W L : Type} [Fintype V] [Fintype W] [Fintype L]
    (G : Net V L) (H : Net W L) :
    twice G H = 0 ↔ ∃ e : V ≃ W, Realizes H (cl G ∘ e.symm) := by
  rw [zeroCounts]
  constructor
  · intro h
    have card (s : Finset L) :
        Fintype.card {x // cl G x = s} = Fintype.card {x // cl H x = s} := by
      simpa [Fintype.card_subtype,fiber] using h s
    let f (s : Finset L) := Fintype.equivOfCardEq (card s)
    let e := (Equiv.sigmaFiberEquiv (cl G)).symm.trans
      ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv (cl H)))
    refine ⟨e,(local_sets H _).mpr ?_⟩
    funext y
    exact ((f (cl H y)).symm ⟨y,rfl⟩).property
  · rintro ⟨e,h⟩ s
    have eq := (local_sets H _).mp h
    have same (x : V) : cl H (e x) = cl G x := by simp [← eq]
    have mem (x : V) : x ∈ fiber G s ↔ e x ∈ fiber H s := by simp [fiber,same]
    apply card_bij (fun x _ => e x) (fun x => (mem x).mp) (fun _ _ _ _ h => e.injective h)
    intro w hw
    obtain ⟨x,rfl⟩ := e.surjective w
    exact ⟨x,(mem x).mpr hw,rfl⟩

end RFOrder
