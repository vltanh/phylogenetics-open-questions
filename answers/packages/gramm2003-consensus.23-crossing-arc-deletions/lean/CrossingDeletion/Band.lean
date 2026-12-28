module
public import CrossingDeletion.Halo
@[expose] public noncomputable section
namespace CrossingDeletion
open scoped Classical
open Finset
variable {s t : Word} {ka kb K i j u v : ℕ} {ps : List Pair} {p q : Pair}

variable {E : Finset Pair} {a b : List ℕ} {D U : Finset ℕ}

def flipped (E : Finset Pair) := E.image Prod.swap

@[simp] theorem mem_flipped : p ∈ flipped E ↔ p.swap ∈ E := by
  cases p
  simp [flipped]

theorem Realizes.flip (h : Realizes s t E ka kb) : Realizes t s (flipped E) kb ka := by
  have sz : (flipped E).card = E.card := card_image_of_injective _ Prod.swap_injective
  refine ⟨fun p hp => And.symm (h.active _ (mem_flipped.mp hp)),
    fun p hp q hq => (h.order _ (mem_flipped.mp hp) _ (mem_flipped.mp hq)).symm,
    sz.symm ▸ h.right,sz.symm ▸ h.left,fun p hp => (h.letters _ (mem_flipped.mp hp)).symm,
    fun p hp q hq => (h.arcs _ (mem_flipped.mp hp) _ (mem_flipped.mp hq)).symm⟩

def code (E : Finset Pair) (i : ℕ) : Option ℕ :=
  if h : ∃ j, (i,j) ∈ E then some h.choose else none

theorem code_iff (h : Chain E) : code E i = some j ↔ (i,j) ∈ E := by
  unfold code
  split
  next e =>
    rw [Option.some.injEq]
    exact ⟨fun eq => eq ▸ e.choose_spec,fun hx =>
      congrArg Prod.snd (h.inj e.choose_spec hx (.inl rfl))⟩
  next e => exact iff_of_false (by simp) (fun hx => e ⟨_,hx⟩)

theorem code_gaps (s : Word) (E : Finset Pair) :
    gaps s (code E) = missing s E Prod.fst := by
  ext x
  simp [gaps,code,missing,mem_image]

theorem Realizes.encode_side (h : Realizes s t E ka kb) (hs : Valid s) (ht : Valid t) :
    Side s t (ka+kb) ka (code E) (marked s.pos s t E (ka+kb)) := by
  refine ⟨?_,h.marked_card hs ht _,?_,?_,?_⟩
  · rw [code_gaps]; exact (h.lost hs ht).1
  · rw [code_gaps]
    intro i hi
    exact mem_union_left _ (shade_in (List.mem_toFinset.mp (mem_sdiff.mp hi).1) hi
      (by unfold near; omega))
  · intro i _ u hu
    have hp := (code_iff h.order).mp hu
    have z := h.displacement hs ht hp
    exact ⟨(h.active _ hp).2,h.letters _ hp,by simp only at z; unfold near; omega⟩
  intro i _ j _ _ u v hu hv
  have hp := (code_iff h.order).mp hu
  have hq := (code_iff h.order).mp hv
  exact ⟨fun e => ⟨h.order _ hp _ hq,fun r => h.constant_shift hs ht hp hq r.1 e⟩,
    (h.arcs _ hp _ hq).mp,(h.arcs _ hq _ hp).mp⟩

theorem Realizes.encode (h : Realizes s t E ka kb) (hs : Valid s) (ht : Valid t) :
    instanceOK s t ka kb := by
  have r := h.flip.encode_side ht hs
  rw [add_comm kb ka] at r
  refine ⟨_,_,_,_,h.encode_side hs ht,r,?_⟩
  intro i _ j _ hnear
  constructor
  · rw [code_iff h.order,code_iff h.flip.order,mem_flipped]
    rfl
  intro reg u v hu hv
  have hp := (code_iff h.order).mp hu
  have hq : (v,j) ∈ E := mem_flipped.mp ((code_iff h.flip.order).mp hv)
  have z := h.displacement hs ht hq
  apply h.constant_shift hs ht hp hq reg.1
  unfold near at *
  simp only at z ⊢
  omega

end CrossingDeletion
