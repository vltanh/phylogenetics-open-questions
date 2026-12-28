module

public import ComparableLadder.ReduceDefs
public import ComparableLadder.Cherry

@[expose] public section

namespace ComparableLadder

namespace Net
open Proof
open scoped Classical

variable {N : Net} {S T : Set ℕ} {u v w t p q r x y z a b c d l : ℕ}

namespace Peel
variable {D : Set ℕ} (h : N.Peel D b) (H : N.normal)

theorem skip (hx : x ∉ D) (hy : y ∉ D) (e : N.edge x y) :
    (N.erase D b).edge x y := ⟨hx,hy,y,e,.inl rfl⟩

theorem bypass (hx : x ∉ D) (hu : u ∈ D) (hy : y ∉ D) (e : N.edge x u) (f : N.edge u y) :
    (N.erase D b).edge x y := ⟨hx,hy,u,e,.inr ⟨hu,f⟩⟩

def expand (N : Net) (D S : Set ℕ) :=
  {x | (x ∉ D ∧ x ∈ S) ∨ (x ∈ D ∧ ∃ y, y ∉ D ∧ N.edge x y ∧ y ∈ S)}

theorem inflate (p : (N.erase D b).path S x y) (hx : x ∉ D) : N.path (expand N D S) x y := by
  induction p with
  | refl hi => exact .refl (.inl ⟨hx,hi⟩)
  | @step u v prev e hv ih =>
    obtain ⟨_,hn,w,ew,rfl|⟨hw,ew'⟩⟩ := e
    · exact ih.step ew (.inl ⟨hn,hv⟩)
    exact (ih.step ew (.inr ⟨hw,v,hn,ew',hv⟩)).step ew' (.inl ⟨hn,hv⟩)

theorem large (p : (N.erase D b).reaches x y) : N.reaches x y := by
  by_cases he : x = y
  · exact he ▸ reaches.refl _ _
  obtain ⟨u,hu,_⟩ := path.first p he
  exact (inflate p hu.1).reach

include h

theorem kept (hy : y ∈ (N.erase D b).X) : y ∉ D := by
  obtain ⟨hn,hm⟩ := Finset.mem_erase.mp hy
  exact fun he => hn ((h.labels y hm).mp he)

theorem compress {y : ℕ} (hx : x ∉ D) (p : N.path S x y) (hy : y ∉ D) :
    (N.erase D b).path S x y := by
  suffices aux : (y ∉ D → (N.erase D b).path S x y) ∧
      (y ∈ D → ∀ z, z ∉ D → N.edge y z → z ∈ S → (N.erase D b).path S x z) from aux.1 hy
  clear hy
  induction p with
  | refl hi => exact ⟨fun _ => .refl hi, fun h₁ => (hx h₁).elim⟩
  | @step u v prev e hv ih =>
    constructor
    · intro hn
      by_cases hu : u ∈ D
      · exact ih.2 hu v hn e hv
      exact .step (ih.1 hu) (skip hu hn e) hv
    intro hg z hz f hs
    have hu := (h.frontier hg hz f).2.2.1 u e
    exact .step (ih.1 hu) (bypass hu hg hz e f) hs

theorem short (hx : x ∉ D) (hy : y ∉ D) (p : N.reaches x y) :
    (N.erase D b).reaches x y := h.compress hx p hy

theorem distinct (i : ℕ) (hi : i ∈ expand N D Sᶜ) : i ∉ expand N D S := by
  rintro (⟨h₁,h₂⟩|⟨h₁,v,hv,e,h₂⟩)
  · rcases hi with ⟨_,a⟩|⟨a,_⟩
    · exact a h₂
    exact h₁ a
  rcases hi with ⟨a,_⟩|⟨_,u,hu,f,h₃⟩
  · exact a h₁
  exact h₃ ((h.frontier h₁ hv e).2.2.2 u hu f ▸ h₂)

theorem exit_path {w : ℕ} (H : N.normal) (hw : w ∈ D) (p : N.path S w x) (hx : x ∉ D) :
    ∃ v, v ∉ D ∧ N.edge w v ∧ N.path S v x := by
  obtain ⟨v,e,m⟩ := p.first (by rintro rfl; exact hx hw)
  by_cases hv : v ∈ D
  · obtain ⟨u,hu,f,_⟩ := exit_path H hv m hx
    exact ((h.frontier hv hu f).2.2.1 w e hw).elim
  exact ⟨v,hv,e,m⟩
termination_by N.rank x - N.rank w
decreasing_by
  have e₁ := H.growth e
  have e₂ := m.inc H
  omega

theorem visible_iff (hv : v ∉ D) (hx : x ∉ D) :
    (N.erase D b).visible v x ↔ N.visible v x := by
  constructor
  · exact fun f S p => f S (h.compress h.keep p hx)
  intro f S p
  rcases f _ (inflate p h.keep) with ⟨_,hs⟩|⟨hd,_⟩
  · exact hs
  exact (hv hd).elim

theorem display_iff (H : N.normal) (hx : x ∉ D) (hy : y ∉ D) (hz : z ∉ D) :
    (N.erase D b).displays x y z ↔ N.displays x y z := by
  constructor
  · rintro ⟨w,U,hu,hw,ht⟩
    have live : w ∉ D := by
      by_cases he : w = x
      · exact he.symm ▸ hx
      obtain ⟨_,e,_⟩ := hw.first he
      exact e.1
    exact ⟨w,expand N D U,inflate hu h.keep,(inflate hw live).mono (fun {i} hi => h.distinct (S := U) i hi),
      (inflate ht live).mono (fun {i} hi => h.distinct (S := U) i hi)⟩
  rintro ⟨w,U,hu,hw,ht⟩
  by_cases hl : w ∈ D
  · obtain ⟨i,hi,e,p⟩ := h.exit_path H hl hw hx
    obtain ⟨j,hj,f,q⟩ := h.exit_path H hl ht hy
    have eq := (h.frontier hl hi e).2.2.2 j hj f
    subst j
    exact ⟨i,U,h.compress h.keep hu hz,h.compress hi p hx,h.compress hi q hy⟩
  exact ⟨w,U,h.compress h.keep hu hz,h.compress hl hw hx,h.compress hl ht hy⟩

end Peel
end Net
end ComparableLadder
