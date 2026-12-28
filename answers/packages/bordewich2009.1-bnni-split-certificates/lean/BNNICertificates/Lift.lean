module
public import BNNICertificates.Saturate
@[expose] public noncomputable section
namespace BNNICertificates
open scoped Classical
open Finset

variable {C a b s t : Side} {F G H : Topology} {i j n : ℕ}

namespace Ports
variable {k : ℕ} (P : Ports n k)

theorem fill_mem (h : binary n F) (v : binary k H) (hs : Admits k s) :
    P.expand s ∈ P.fill F H ↔ s ∈ H := by
  constructor
  · intro m1
    rcases mem_union.mp m1 with u|u
    · obtain ⟨t,ht,e⟩ := mem_image.mp u
      rwa [← P.inject (v.2.2.1 _ ht).1 hs.1 e]
    exact False.elim ((P.separated h hs u).1 rfl)
  exact fun e => mem_union_left _ (mem_image_of_mem _ e)

theorem fill_binary (h : binary n F) (a : P.Refines F) (v : binary k H) :
    binary n (P.fill F H) := by
  have va (s) (hs : s ∈ H) : Admits k s := v.2.2.1 _ hs
  refine ⟨h.1,?_,?_,?_⟩
  · have dis : Disjoint (H.image P.expand) (P.fringeAll F) := by
      rw [disjoint_left]
      intro t ht u
      obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
      exact (P.separated h (va s hs) u).1 rfl
    have inj : Set.InjOn P.expand ↑H :=
      fun _ u _ w => P.inject (va _ u).1 (va _ w).1
    rw [fill,card_union_of_disjoint dis,card_image_iff.mpr inj,v.2.1,(P.size h a).2.2.1]
    have m := P.count (Subset.refl («universe» k))
    rw [expand,P.union,«universe»,«universe»,card_range,card_range] at m
    have := P.many
    omega
  · intro s hs
    rcases mem_union.mp hs with u|u
    · obtain ⟨b,hb,rfl⟩ := mem_image.mp u
      exact P.valid (va b hb)
    exact h.2.2.1 _ (P.fringe_sub u)
  intro s hs t ht
  rcases mem_union.mp hs with us|us <;> rcases mem_union.mp ht with ut|ut
  · obtain ⟨b,hb,rfl⟩ := mem_image.mp us
    obtain ⟨c,hc,rfl⟩ := mem_image.mp ut
    exact (P.compat (va _ hb).1 (va _ hc).1).mpr (v.2.2.2 _ hb _ hc)
  · obtain ⟨b,hb,rfl⟩ := mem_image.mp us
    exact (P.separated h (va _ hb) ut).2
  · obtain ⟨c,hc,rfl⟩ := mem_image.mp ut
    exact (P.separated h (va _ hc) us).2.flip
  exact h.2.2.2 _ (P.fringe_sub us) _ (P.fringe_sub ut)

theorem fill_sub (F H : Topology) : P.fringeAll F ⊆ P.fill F H := subset_union_right

theorem view_fill (h : binary n F) (v : binary k H) : P.view (P.fill F H) = H := by
  ext s
  rw [P.mem_view]
  exact ⟨fun e => (P.fill_mem h v e.1).mp e.2,fun e =>
    ⟨v.2.2.1 _ e,(P.fill_mem h v (v.2.2.1 _ e)).mpr e⟩⟩

theorem fringe_fill (F : Topology) (v : binary k H) (hi : i ∈ «universe» k) :
    P.fringe (P.fill F H) i = P.fringe F i := by
  ext s
  simp only [fringe,mem_filter]
  constructor
  · rintro ⟨m,r⟩
    rcases mem_union.mp m with a|a
    · obtain ⟨b,hb,rfl⟩ := mem_image.mp a
      exact False.elim (P.outer_test (v.2.2.1 _ hb) hi r)
    exact ⟨P.fringe_sub a,r⟩
  rintro ⟨m,r⟩
  exact ⟨P.fill_sub _ _ (mem_biUnion.mpr ⟨_,hi,mem_filter.mpr ⟨m,r⟩⟩),r⟩

theorem fill_frame (h : binary n F) (v : binary k H) : P.Refines (P.fill F H) := by
  intro s hs
  rcases mem_union.mp hs with a|a
  · left
    rwa [inner,P.view_fill h v]
  right
  obtain ⟨i,hi,m⟩ := mem_biUnion.mp a
  exact mem_biUnion.mpr ⟨i,hi,by rwa [P.fringe_fill _ v hi]⟩

theorem lift_diff (hf : binary n F) (h : binary k H) (g : binary k G)
    (d : H \ G = {s}) : P.fill F H \ P.fill F G = {P.expand s} := by
  ext t
  constructor
  · intro u
    obtain ⟨a,b⟩ := mem_sdiff.mp u
    rcases mem_union.mp a with m|m
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp m
      have no := mt (P.fill_mem hf g (h.2.2.1 _ hz)).mpr b
      have e : z = s := mem_singleton.mp (d ▸ (mem_sdiff.mpr ⟨hz,no⟩ : z ∈ H \ G))
      simp [e]
    exact False.elim (b (P.fill_sub _ _ m))
  intro u
  obtain rfl := mem_singleton.mp u
  obtain ⟨hs,no⟩ := mem_sdiff.mp (d.symm ▸ mem_singleton_self s : s ∈ H \ G)
  exact mem_sdiff.mpr ⟨(P.fill_mem hf h (h.2.2.1 _ hs)).mpr hs,
    mt (P.fill_mem hf g (h.2.2.1 _ hs)).mp no⟩

theorem lift_move (h : binary n F) (a : P.Refines F) (v : neighbor k (P.view F) H) :
    neighbor n F (P.fill F H) := by
  obtain ⟨s,t,w⟩ := v.swap
  have eq : P.fill F (P.view F) = F := P.split_frame a
  have x := P.lift_diff h v.1 v.2.1 w.1
  have y := P.lift_diff h v.2.1 v.1 w.2
  rw [eq] at x y
  exact ⟨h,P.fill_binary h a v.2.1,card_eq_one.mpr ⟨_,x⟩,card_eq_one.mpr ⟨_,y⟩⟩

end Ports
end BNNICertificates
