module

public import SpectralRecovery.Transition

set_option autoImplicit false

@[expose] public section

namespace SpectralRecovery.Packets
noncomputable section
open scoped Classical

open Finset

variable {E F I J : Type} [Fintype E] [Fintype F]

omit [Fintype E] in
private lemma reflects (f : E → F) (g : F → E) (hf : Function.Injective f)
    (hg : Function.Injective g) (P : E → Prop) (Q : F → Prop)
    (a : ∀ i, P i → Q (f i)) (b : ∀ j, Q j → P (g j)) (i : E) (h : Q (f i)) : P i := by
  let u : Subtype P → Subtype Q := fun e => ⟨f e.val,a _ e.property⟩
  let v : Subtype Q → Subtype P := fun e => ⟨g e.val,b _ e.property⟩
  have hu : Function.Injective u := fun _ _ e => Subtype.ext (hf (congrArg Subtype.val e))
  have hv : Function.Injective v := fun _ _ e => Subtype.ext (hg (congrArg Subtype.val e))
  have sur : Function.Surjective u := Function.Surjective.of_comp (Finite.surjective_of_injective (hu.comp hv))
  obtain ⟨z,hz⟩ := sur ⟨f i,h⟩
  have eq : z.val = i := hf (congrArg Subtype.val hz)
  exact eq ▸ z.property

omit [Fintype E] [Fintype F] in
private lemma full_vector {G : Layers E} {H : Layers F} (C : Cover G I) (f : Placement G H)
    (h : ∀ i, C.vector H f i = G.transition (C.src i) (C.dst i))
    (e t : E) (hne : G.transition e t ≠ 0) :
    H.transition (f.val e) (f.val t) = G.transition e t := by
  obtain ⟨i,rfl,rfl⟩ := (C.full _ _).mp hne
  exact h i

/-- `thm:layers` Mutual packet observations identify the epoch populations, rates, marks and transition matrices. -/
theorem recover_layers [Fintype I] [Fintype J] (G : Layers E) (H : Layers F)
    (C : Cover G I) (D : Cover H J) (K : ℕ) (L : I → ℕ) (M : J → ℕ)
    (hk : 0 < K) (bound : (Fintype.card E)^2 + (Fintype.card F)^2 ≤ K)
    (h : C.Observed H K L) (j : D.Observed G K M) : Exact G H := by
  obtain ⟨f,hf⟩ := C.matched_transitions H K L hk bound h
  obtain ⟨g,hg⟩ := D.matched_transitions G K M hk (by rwa [Nat.add_comm]) j
  have fi := f.property.1
  have gi := g.property.1
  have sur : Function.Surjective f.val :=
    Function.Surjective.of_comp (Finite.surjective_of_injective (fi.comp gi))
  refine ⟨Equiv.ofBijective f.val ⟨fi,sur⟩,f.property,?_,?_⟩
  · intro e
    change H.mark (f.val e) = G.mark e
    cases eq : G.mark e with
    | some c => exact f.property.2.1.2 _ c eq
    | none =>
      cases hh : H.mark (f.val e) with
      | none => rfl
      | some c =>
        have := reflects f.val g.val fi gi (fun x => G.mark x = some c)
          (fun y => H.mark y = some c) (fun x => f.property.2.1.2 x c)
          (fun y => g.property.2.1.2 y c) e hh
        simp [eq] at this
  · intro e t
    change H.transition (f.val e) (f.val t) = G.transition e t
    by_cases he : G.transition e t ≠ 0
    · exact full_vector C f hf e t he
    rw [not_ne_iff.mp he]
    by_contra bad
    apply he
    exact reflects (Prod.map f.val f.val) (Prod.map g.val g.val)
      (fi.prodMap fi) (gi.prodMap gi)
      (fun x => G.transition x.1 x.2 ≠ 0) (fun x => H.transition x.1 x.2 ≠ 0)
      (fun x hx => (full_vector C f hf _ _ hx).trans_ne hx)
      (fun y hy => (full_vector D g hg _ _ hy).trans_ne hy) (e,t) bad

end
end SpectralRecovery.Packets
