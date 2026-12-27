module

public import FixedLeafSymmetry.Bud

set_option autoImplicit false

@[expose] public section

namespace FixedLeafSymmetry
open Finset Relation

noncomputable section

open scoped Classical

variable {n : ℕ}

namespace Net

variable {G : Net n}

namespace Bud

variable {H : Net n} {a : Bud G} {b : Bud H}

def sends (e : a.expand.Iso b.expand) := ∃ i j, e.f (twig i) = twig j

theorem sends_rev (e : a.expand.Iso b.expand) (h : sends e) : sends e.symm := by
  obtain ⟨i,j,hij⟩ := h
  exact ⟨j,i, (e.f.symm_apply_eq).mpr hij.symm⟩

theorem enters {x : Space G} (i) (h : 0 < a.expand.w x (joint i)) : ∃ j, x = twig j := by
  rcases x with x|⟨(_|_),j⟩
  · exact (Nat.lt_irrefl _ h).elim
  · exact (Nat.lt_irrefl _ h).elim
  exact ⟨j,rfl⟩

theorem leaves {x : Space G} (i) (h : 0 < a.expand.w (twig i) x) : ∃ j, x = joint j := by
  rcases x with x|⟨(_|_),j⟩
  · exact (Nat.lt_irrefl _ h).elim
  · exact ⟨j,rfl⟩
  exact (Nat.lt_irrefl _ h).elim

theorem sends_joint (e : a.expand.Iso b.expand) (h : sends e) (k) :
    ∃ l, e.f (joint k) = joint l := by
  obtain ⟨i,j,hij⟩ := h
  have hw := e.arc (twig i) (joint k)
  rw [hij] at hw
  exact leaves j (a := b) (x := e.f (joint k))
    (lt_of_lt_of_eq (show 0 < a.expand.w (twig i) (joint k) from Nat.one_pos) hw.symm)

theorem sends_twig (e : a.expand.Iso b.expand) (h : sends e) (k) :
    ∃ l, e.f (twig k) = twig l := by
  obtain ⟨j,hj⟩ := sends_joint e h true
  have hw := e.arc (twig k) (joint true)
  rw [hj] at hw
  exact enters j (a := b) (x := e.f (twig k))
    (lt_of_lt_of_eq (show 0 < a.expand.w (twig k) (joint true) from Nat.one_pos) hw.symm)

theorem sends_base (e : a.expand.Iso b.expand) (h : sends e) (x : G.V) :
    ∃ y : H.V, e.f (base x) = base y := by
  generalize he : e.f (base x) = z
  change Space H at z
  rcases z with y|⟨(_|_),j⟩
  · exact ⟨y, rfl⟩
  · obtain ⟨k,hk⟩ := sends_joint e.symm (sends_rev e h) j
    have bad : base x = joint k := ((e.f.eq_symm_apply).mpr he).trans hk
    contradiction
  obtain ⟨k,hk⟩ := sends_twig e.symm (sends_rev e h) j
  have bad : base x = twig k := ((e.f.eq_symm_apply).mpr he).trans hk
  contradiction

theorem reconstruct (e : a.expand.Iso b.expand) (h : sends e) :
    ∃ d : G.Iso H, d.f a.t = b.t ∧ ∀ x, e.f (base x) = base (d.f x) := by
  choose f hf using sends_base e h
  have hi : Function.Injective f := by
    intro x y he
    exact Sum.inl.inj (e.f.injective ((hf x).trans ((congrArg base he).trans (hf y).symm)))
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x, hx⟩ := sends_base e.symm (sends_rev e h) y
    have hp := (e.f.symm_apply_eq).mp hx
    exact ⟨x, Sum.inl.inj ((hf x).symm.trans hp.symm)⟩
  have ht : f a.t = b.t := by
    obtain ⟨i,j,hij⟩ := h
    have hp := e.arc (base a.t) (twig i)
    rw [hf, hij] at hp
    change point b.t (f a.t) = point a.t a.t at hp
    by_contra hn
    simp [point_ne (Ne.symm hn)] at hp
  refine ⟨⟨Equiv.ofBijective f ⟨hi,hs⟩, ?_, ?_⟩, ht, hf⟩
  · intro x
    have hg := e.kind (base x)
    rw [hf] at hg
    exact hg
  intro x y
  change H.w (f x) (f y) = G.w x y
  by_cases hx : a.t = x
  · subst x
    obtain ⟨i,hi'⟩ := sends_joint e h true
    obtain ⟨j,hj'⟩ := sends_joint e h false
    have hne : i ≠ j := by
      intro hij
      have ht' : joint (G := G) true = joint false :=
        e.f.injective (hi'.trans ((congrArg joint hij).trans hj'.symm))
      simp [joint] at ht'
    rw [ht, a.row, b.row]
    have h₁ := e.arc (joint true) (base y)
    have h₂ := e.arc (joint false) (base y)
    rw [hi', hf] at h₁
    rw [hj', hf] at h₂
    change point (b.child i) (f y) = point (a.child true) y at h₁
    change point (b.child j) (f y) = point (a.child false) y at h₂
    cases i <;> cases j <;> grind
  have hh := e.arc (base x) (base y)
  rw [hf, hf] at hh
  change (if b.t = f x then 0 else H.w (f x) (f y)) =
    (if a.t = x then 0 else G.w x y) at hh
  rwa [ite_eq_right (by rw [← ht]; exact hi.ne hx), ite_eq_right hx] at hh

theorem fixed_joints (e : a.expand.Iso a.expand) (h : ∀ i, e.f (joint i) = joint i)
    (ha : ¬G.Symmetric) (x : G.V) : e.f (base x) = base x := by
  have hw := e.arc (twig true) (joint true)
  rw [h] at hw
  obtain ⟨i,hi⟩ := enters true (a := a) (x := e.f (twig true))
    (lt_of_lt_of_eq (show 0 < a.expand.w (twig true) (joint true) from Nat.one_pos) hw.symm)
  obtain ⟨d, _, hd⟩ := reconstruct e ⟨true,i,hi⟩
  rw [hd, show d.f x = x from by_contra fun hn => ha ⟨d,x,hn⟩]

theorem swap_fixed (a : Bud G) (x : a.expand.V) (h : a.expand.K x = .ret) : a.swap.f x = x := by
  change Space G at x
  rcases x with x|⟨(_|_),i⟩
  · rfl
  · rfl
  contradiction

theorem recognized (e : a.expand.Iso b.expand) (hb : ¬H.Symmetric) : sends e := by
  let s := (e.symm.trans a.swap).trans e
  have hs (i) : s.f (joint i) = joint i := by
    have hk : a.expand.K (e.f.symm (joint i)) = .ret := e.symm.kind (joint i)
    change e.f (a.swap.f (e.f.symm (joint i))) = _
    rw [a.swap_fixed _ hk]
    exact e.f.apply_symm_apply _
  have hm : s.f (e.f (twig true)) ≠ e.f (twig true) := by
    change e.f (a.swap.f (e.f.symm (e.f (twig true)))) ≠ _
    rw [e.f.symm_apply_apply (twig true)]
    exact e.f.injective.ne (show twig (G := G) false ≠ twig true by simp [twig])
  have hk : b.expand.K (e.f (twig true)) = .tree := e.kind _
  generalize he : e.f (twig true) = y at hm hk
  change Space H at y
  rcases y with y|⟨(_|_),i⟩
  · exact (hm (fixed_joints s hs hb y)).elim
  · contradiction
  exact ⟨true,i,he⟩

end Bud

end Net

end
end FixedLeafSymmetry
