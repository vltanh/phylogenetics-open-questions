module
public import TreeChoice.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace TreeChoice
open Finset
open scoped Classical

variable {X P Q : Type} {d : X → X → ℝ} {o : X}

theorem lengths (p : Paths X P d o) (x y : X) : p.common x y = fork d o x y := by
  unfold fork
  linarith only [p.join x y]

theorem reunion (p : Paths X P d o) (x y : X) (t : ℝ)
    (hx : t ∈ Set.Icc 0 (d o x)) (hy : t ∈ Set.Icc 0 (d o y)) :
    p.point x t = p.point y t ↔ t ≤ fork d o x y := by
  rw [← p.apart, p.arc x y t hx t hy, min_self, lengths]
  constructor
  · intro h
    linarith only [h, min_le_right t (fork d o x y)]
  · intro h
    rw [min_eq_left h]
    ring

theorem uniqueness (p : Paths X P d o) (q : Paths X Q d o) :
    ∃ f : P ≃ Q, (∀ a b, q.len (f a) (f b) = p.len a b) ∧
      ∀ x, ∀ t ∈ Set.Icc 0 (d o x), f (p.point x t) = q.point x t := by
  choose x t ht hx using p.all
  let f := fun a => q.point (x a) (t a)
  have iso (a b : P) : q.len (f a) (f b) = p.len a b := by
    unfold f
    rw [q.arc _ _ _ (ht a) _ (ht b), lengths q, ← lengths p,
      ← p.arc _ _ _ (ht a) _ (ht b), hx, hx]
  have respects (y : X) (u : ℝ) (hu : u ∈ Set.Icc 0 (d o y)) :
      f (p.point y u) = q.point y u := by
    apply (q.apart _ _).mp
    unfold f
    rw [q.arc _ _ _ (ht _) _ hu, lengths q, ← lengths p,
      ← p.arc _ _ _ (ht _) _ hu, hx]
    exact (p.apart _ _).mpr rfl
  have inj : Function.Injective f := by
    intro a b h
    exact (p.apart _ _).mp ((iso a b).symm.trans ((q.apart _ _).mpr h))
  have surj : Function.Surjective f := by
    intro b
    obtain ⟨y,u,hu,rfl⟩ := q.all b
    exact ⟨_,respects y u hu⟩
  exact ⟨Equiv.ofBijective f ⟨inj,surj⟩,iso,respects⟩

theorem sequential (p : Paths X P d o) (S : Finset X) (ne : S.Nonempty) (y : X) :
    ∃ x ∈ S, let h := fork d o y x
             0 ≤ h ∧ h ≤ d o y ∧ h ≤ d o x ∧
               ∀ t ∈ Set.Icc 0 (d o y),
                 (∃ z ∈ S, ∃ u ∈ Set.Icc 0 (d o z), p.point y t = p.point z u) ↔ t ≤ h := by
  obtain ⟨x,hx,top⟩ := S.exists_max_image (fork d o y) ne
  have bounds := p.bounded y x
  rw [lengths, le_min_iff] at bounds
  refine ⟨x,hx,bounds.1,bounds.2.1,bounds.2.2,?_⟩
  intro t ht
  constructor
  · rintro ⟨z,hz,u,hu,eq⟩
    have e := (p.apart _ _).mpr eq
    rw [p.arc y z t ht u hu] at e
    have l := min_le_left (min t u) (p.common y z)
    have et : t = u := by
      linarith only [e, l.trans (min_le_left _ _), l.trans (min_le_right _ _)]
    subst u
    exact ((reunion p y z t ht hu).mp eq).trans (top z hz)
  · intro small
    have hu : t ∈ Set.Icc 0 (d o x) := ⟨ht.1,small.trans bounds.2.2⟩
    exact ⟨x,hx,t,hu,(reunion p y x t ht hu).mpr small⟩

end TreeChoice
