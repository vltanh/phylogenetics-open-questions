module

public import MasnHardness.Objective
public import MasnHardness.GraftLaws

set_option autoImplicit false

@[expose] public section

namespace MasnHardnessChallenge
noncomputable section
open Finset
open scoped Classical

variable {V W α β : Type} [DecidableEq V] [DecidableEq W]
  {N : Network V α} {P : Network W β} {u v w : V}
  {A B C : Set V} {a b : α} {t l r : Form α}

def Form.map (g : α → β) : Form α → Form β
  | .leaf a => .leaf (g a)
  | .fork l r => .fork (l.map g) (r.map g)

variable {f : V → W} {g : α → β}

lemma Span.push
    (h : Span N A u t) (hi : Set.InjOn f (↑N.vertices : Set V))
    (el : ∀ x y, Edge N x y → Edge P (f x) (f y))
    (la : ∀ x a, N.label x = some a → P.label (f x) = some (g a))
    {U : Set W} (s : ∀ x ∈ A, x ∈ N.vertices → f x ∈ U) :
    Span P U (f u) (t.map g) := by
  induction h generalizing U with
  | tip h e => exact .tip (s _ h (lab_mem e)) (la _ _ e)
  | pass h e _ ih => exact .pass (s _ h (edge_src e)) (el _ _ e) (ih s)
  | @fork A u x y l r B C h e q i j d _ _ ih it =>
    let B' := f '' (B ∩ (↑N.vertices : Set V))
    let C' := f '' (C ∩ (↑N.vertices : Set V))
    refine .fork (s _ h (edge_src e)) (el _ _ e) (el _ _ q)
      (show B' ⊆ U from ?_) (show C' ⊆ U from ?_) ?_
      (ih (fun z hz mz => ⟨z,⟨hz,mz⟩,rfl⟩)) (it (fun z hz mz => ⟨z,⟨hz,mz⟩,rfl⟩))
    · rintro _ ⟨z,⟨hz,mz⟩,rfl⟩
      exact s z (i hz) mz
    · rintro _ ⟨z,⟨hz,mz⟩,rfl⟩
      exact s z (j hz) mz
    · apply Set.disjoint_left.mpr
      rintro _ ⟨z,⟨hz,mz⟩,rfl⟩ ⟨w,⟨hw,mw⟩,eq⟩
      obtain rfl := hi mw mz eq
      exact Set.disjoint_left.mp d hz hw

lemma realizes.map
    (h : realizes N t) (hi : Set.InjOn f (↑N.vertices : Set V))
    (el : ∀ x y, Edge N x y → Edge P (f x) (f y))
    (la : ∀ x a, N.label x = some a → P.label (f x) = some (g a)) :
    realizes P (t.map g) :=
  ⟨_,h.at_start.push hi el la (fun _ _ _ => Set.mem_univ _)⟩

lemma realizes.numbered (h : realizes N t) (hg : Function.Injective g) :
    realizes (number N g hg) (t.map g) := by
  apply h.map (code_inj N) (fun _ _ e => pair_in e)
  intro x a ha
  exact (mark_code g (lab_mem ha)).trans (by simp [ha])

lemma realizes.decoded {hg : Function.Injective g} {s : Form β}
    (h : realizes (number N g hg) s) (d : β → α) (hd : Function.LeftInverse d g) :
    realizes N (s.map d) := by
  refine h.map (f:=decode N) ?_ (fun _ _ e => edge_decode e) ?_
  · intro i mi j nj e
    obtain ⟨x,m,rfl⟩ := mem_image.mp mi
    obtain ⟨y,n,rfl⟩ := mem_image.mp nj
    rw [decode_code m,decode_code n] at e
    exact congrArg _ e
  · intro i b hb
    obtain ⟨x,m,rfl⟩ := mem_image.mp (lab_mem hb)
    change mark N g (code N x) = some b at hb
    rw [mark_code _ m,Option.map_eq_some_iff] at hb
    obtain ⟨a,ha,rfl⟩ := hb
    rw [decode_code m,hd]
    exact ha

variable [DecidableEq α] [DecidableEq β]

lemma Form.tags_map (g : α → β) (t : Form α) : (t.map g).tags = t.tags.image g := by
  induction t <;> simp [Form.map,Form.tags,image_union, *]

lemma number_opt {M : Network W α} (hg : Function.Injective g) (d : β → α)
    (hd : Function.LeftInverse d g) :
    AgreementOpt (number N g hg) (number M g hg) = AgreementOpt N M := by
  rw [Proof.span_opt,Proof.span_opt]
  apply le_antisymm
  · apply opt_upper
    intro t h k
    have p := opt_bound (h.decoded d hd) (k.decoded d hd)
    rw [Form.tags_map,card_image_iff.mpr] at p
    · exact p
    · intro x hx y hy e
      have sub := h.tags
      rw [number_labels] at sub
      obtain ⟨a,_,rfl⟩ := mem_image.mp (sub hx)
      obtain ⟨b,_,rfl⟩ := mem_image.mp (sub hy)
      rw [hd,hd] at e
      exact congrArg _ e
  · apply opt_upper
    intro t h k
    have p := opt_bound (h.numbered hg) (k.numbered hg)
    rwa [Form.tags_map,card_image_of_injective _ hg] at p

end
end MasnHardnessChallenge
