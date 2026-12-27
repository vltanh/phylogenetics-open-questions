module

public import FixedLeafSymmetry.Insert

set_option autoImplicit false

@[expose] public section

namespace FixedLeafSymmetry
open Finset Relation

noncomputable section

open scoped Classical

variable {n : ℕ}

namespace Net

variable {G : Net n}

namespace Pair

variable {H : Net n} {p : Pair G} {q : Pair H}

/-- A cross-mark preserving isomorphism determines the restriction to the old vertices,
including both subdivided arcs. -/
theorem descends (e : p.step.Iso q.step) (hf : e.f fork = fork) (hm : e.f merge = merge) :
    ∃ j : G.Iso H, (∀ x, e.f (old x) = old (j.f x)) ∧
      j.f p.a = q.a ∧ j.f p.b = q.b ∧ j.f p.c = q.c ∧ j.f p.d = q.d := by
  have ex (x : G.V) : ∃ y : H.V, e.f (old x) = old y := by
    have hn : e.f (old x) ≠ fork := fun h => (show old x ≠ fork by simp [old, fork])
      (e.f.injective (h.trans hf.symm))
    have hn' : e.f (old x) ≠ merge := fun h => (show old x ≠ merge by simp [old, merge])
      (e.f.injective (h.trans hm.symm))
    generalize e.f (old x) = z at hn hn' ⊢
    change Extra H.V at z
    rcases z with y|(_|_)
    · exact ⟨y,rfl⟩
    · exact (hn' rfl).elim
    exact (hn rfl).elim
  choose f he using ex
  have inj : Function.Injective f := by
    intro x y h
    exact Sum.inl.inj (e.f.injective ((he x).trans ((congrArg old h).trans (he y).symm)))
  have surj : Function.Surjective f := by
    intro y
    obtain ⟨x, h⟩ := e.f.surjective (old y)
    change Extra G.V at x
    rcases x with x|(_|_)
    · exact ⟨x, Sum.inl.inj ((he x).symm.trans h)⟩
    · exact (show merge ≠ old y by simp [merge, old]) (hm.symm.trans h) |>.elim
    exact (show fork ≠ old y by simp [fork, old]) (hf.symm.trans h) |>.elim
  have ha : f p.a = q.a := by
    have h := e.arc (old p.a) fork
    rw [he, hf] at h
    change point q.a (f p.a) = point p.a p.a at h
    by_contra hn
    simp [point_ne (Ne.symm hn)] at h
  have hb : f p.b = q.b := by
    have h := e.arc fork (old p.b)
    rw [he, hf] at h
    change point q.b (f p.b) = point p.b p.b at h
    by_contra hn
    simp [point_ne (Ne.symm hn)] at h
  have hc : f p.c = q.c := by
    have h := e.arc (old p.c) merge
    rw [he, hm] at h
    change point q.c (f p.c) = point p.c p.c at h
    by_contra hn
    simp [point_ne (Ne.symm hn)] at h
  have hd : f p.d = q.d := by
    have h := e.arc merge (old p.d)
    rw [he, hm] at h
    change point q.d (f p.d) = point p.d p.d at h
    by_contra hn
    simp [point_ne (Ne.symm hn)] at h
  refine ⟨⟨Equiv.ofBijective f ⟨inj, surj⟩, ?_, ?_⟩, he, ha, hb, hc, hd⟩
  · intro x
    have h := e.kind (old x)
    rw [he] at h
    exact h
  intro x y
  have h := e.arc (old x) (old y)
  rw [he, he] at h
  change q.remain (f x) (f y) = p.remain x y at h
  change H.w (f x) (f y) = G.w x y
  rw [← q.restore, ← p.restore, h, ← ha, ← hb, ← hc, ← hd]
  simp [point, inj.eq_iff]

end Pair

abbrev Flags (G H : Net n) := Σ p : G.Pair, p.step.Iso H

namespace Flags

variable {H Y : Net n}

def mark (z : Flags G Y) : ↥Y.incoming :=
  ⟨(z.2.f fork, z.2.f merge), z.1.mark z.2⟩

theorem collide (x : Flags G Y) (z : Flags H Y) (h : x.mark = z.mark) :
    ∃ j : G.Iso H, (∀ i, x.2.f (old i) = z.2.f (old (j.f i))) ∧
      j.f x.1.a = z.1.a ∧ j.f x.1.b = z.1.b ∧ j.f x.1.c = z.1.c ∧ j.f x.1.d = z.1.d := by
  have h₁ : x.2.f fork = z.2.f fork := congrArg Prod.fst (congrArg Subtype.val h)
  have h₂ : x.2.f merge = z.2.f merge := congrArg Prod.snd (congrArg Subtype.val h)
  obtain ⟨j, hj, ha, hb, hc, hd⟩ := Pair.descends (x.2.trans z.2.symm)
    (by change z.2.f.symm (x.2.f fork) = _; rw [h₁]; exact z.2.f.symm_apply_apply _)
    (by change z.2.f.symm (x.2.f merge) = _; rw [h₂]; exact z.2.f.symm_apply_apply _)
  exact ⟨j, fun i => (z.2.f.symm_apply_eq).mp (hj i), ha, hb, hc, hd⟩

theorem fiber_le (v : ↥Y.incoming) :
    Nat.card {x : Flags G Y // x.mark = v} ≤ G.order := by
  let F := {x : Flags G Y // x.mark = v}
  by_cases hv : Nonempty F
  · obtain ⟨z, hz⟩ := hv.some
    choose j hj h₁ h₂ h₃ h₄ using fun x : F => x.val.collide z (x.property.trans hz.symm)
    have inj : Function.Injective j := by
      intro x y h
      have ha (x y : F) (h : j x = j y) : x.val.1 = y.val.1 := by
        have hi {u w : G.V} (hu : (j x).f u = (j y).f w) : u = w :=
          (j y).f.injective (by rwa [h] at hu)
        exact Subtype.ext (Prod.ext
          (Prod.ext (hi ((h₁ x).trans (h₁ y).symm)) (hi ((h₂ x).trans (h₂ y).symm)))
          (Prod.ext (hi ((h₃ x).trans (h₃ y).symm)) (hi ((h₄ x).trans (h₄ y).symm))))
      have he := ha x y h
      have hc (i) : x.val.2.f (old i) = y.val.2.f (old i) := by rw [hj, hj y, h]
      have hm := x.property.trans y.property.symm
      apply Subtype.ext
      revert he hc hm
      obtain ⟨⟨p,d⟩, _⟩ := x
      obtain ⟨⟨q,c⟩, _⟩ := y
      intro he hc hm
      change p = q at he
      subst q
      have h₅ : d.f fork = c.f fork := congrArg Prod.fst (congrArg Subtype.val hm)
      have h₆ : d.f merge = c.f merge := congrArg Prod.snd (congrArg Subtype.val hm)
      have hd : d = c := by
        apply Iso.ext
        apply Equiv.ext
        intro i
        change Extra G.V at i
        rcases i with i|(_|_)
        · exact hc i
        · exact h₆
        exact h₅
      subst c
      rfl
    exact Nat.card_le_card_of_injective j inj
  have : IsEmpty F := not_nonempty_iff.mp hv
  change Nat.card F ≤ _
  simp

end Flags

end Net

end
end FixedLeafSymmetry
