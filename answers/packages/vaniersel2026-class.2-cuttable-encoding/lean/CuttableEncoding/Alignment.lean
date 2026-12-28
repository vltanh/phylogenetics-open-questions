module

public import CuttableEncoding.Hull
public import CuttableEncoding.Synchronize

set_option autoImplicit false

@[expose] public section

namespace CuttableEncodingProof

open CuttableEncoding

open Probe

theorem kernel_alignment {V W I : Type} [Fintype V] [Fintype W] [Fintype I]
    (K : Kernel V I) (J : Kernel W I) (ordered : I → Prop)
    (p : K.Regular) (q : J.Regular) (d : K.Reads J ordered) :
    K.Aligned J ordered := by
  choose l c h using certify d
  have data := samples d h
  obtain ⟨f,hf,hm⟩ := synchronize p q data (fun _ _ fi fj => mirror_edges p fi fj)
  let v := fun x : I × Bool => K.pin x.1 x.2
  let w := fun x : I × Bool => J.pin x.1 (Kernel.Flip (f x.1) x.2)
  have span : Spans J.rest w := by
    intro y
    obtain ⟨⟨i,a⟩,⟨j,b⟩,hy⟩ := spans q y
    exact ⟨(i,Kernel.Flip (f i) a),(j,Kernel.Flip (f j) b),by simp [w,Probe.flip_flip]; exact hy⟩
  have mat : ∀ x y, K.rest.edist (v x) (v y) = J.rest.edist (w x) (w y) :=
    fun x y => hm x.1 y.1 x.2 y.2
  obtain ⟨e,he,hp⟩ := extend_map p.2.1 q.2.1 (spans p) span mat
  refine ⟨e,f,he,fun i b => hp (i,b),fun i ho => ?_⟩
  exact (hf i (fun hi => hi.1 ho)).trans ((h i).hand ho)

end CuttableEncodingProof
