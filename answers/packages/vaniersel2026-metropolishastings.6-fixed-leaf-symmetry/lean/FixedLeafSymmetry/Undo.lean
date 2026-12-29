module

public import FixedLeafSymmetry.Chord

set_option autoImplicit false

@[expose] public section

namespace FixedLeafSymmetry
open Finset Relation

noncomputable section

open scoped Classical

variable {n : ℕ}

namespace Net

variable {G : Net n}

variable {P Q H : Net n}

structure Undo (G P : Net n) (t u : G.V) (a b c d : P.V) where
  e : Extra P.V ≃ G.V
  ft : e fork = t
  fu : e merge = u
  top : G.K t = .tree
  bottom : G.K u = .ret
  edge : G.w t u = 1
  kind (x) : G.K (e (old x)) = P.K x
  restore (x y) : G.w (e (old x)) (e (old y)) +
    (point a x * point b y + point c x * point d y) = P.w x y
  enterT (x) : G.w (e (old x)) t = point a x
  leaveT (x) : G.w t (e (old x)) = point b x
  enterU (x) : G.w (e (old x)) u = point c x
  leaveU (x) : G.w u (e (old x)) = point d x

namespace Undo

variable {t u : G.V} {v w : H.V} {a b c d : P.V}

def rebase (p : Undo G P t u a b c d) (q : P.Iso Q) :
    Undo G Q t u (q.f a) (q.f b) (q.f c) (q.f d) where
  e := (Equiv.sumCongr q.f.symm (Equiv.refl Bool)).trans p.e
  ft := p.ft
  fu := p.fu
  top := p.top
  bottom := p.bottom
  edge := p.edge
  kind x := (p.kind _).trans (q.symm.kind x)
  restore x y := by
    simpa [point, q.f.eq_symm_apply, old] using
      (p.restore (q.f.symm x) (q.f.symm y)).trans (q.symm.arc x y)
  enterT x := by simpa [point, q.f.eq_symm_apply, old] using p.enterT (q.f.symm x)
  leaveT x := by simpa [point, q.f.eq_symm_apply, old] using p.leaveT (q.f.symm x)
  enterU x := by simpa [point, q.f.eq_symm_apply, old] using p.enterU (q.f.symm x)
  leaveU x := by simpa [point, q.f.eq_symm_apply, old] using p.leaveU (q.f.symm x)

theorem anchors (p : Undo G P t u a b c d) : ((a,b),(c,d)) ∈ P.edges ×ˢ P.edges := by
  have h₁ := p.restore a b
  have h₂ := p.restore c d
  simp only [point_self, one_mul] at h₁ h₂
  simp only [mem_product, mem_edges]
  omega

theorem iso (p : Undo G P t u a b c d) (q : Undo H P v w a b c d) :
    ∃ e : G.Iso H, e.f t = v ∧ e.f u = w := by
  let f := p.e.symm.trans q.e
  have he (x) : f (p.e x) = q.e x := by simp [f]
  have ht : f t = v := by simpa [p.ft, q.ft] using he fork
  have hu : f u = w := by simpa [p.fu, q.fu] using he merge
  have hz {Y : Net n} (x : Y.V) : Y.w x x = 0 :=
    Nat.eq_zero_of_not_pos fun h => (Y.climbs h).ne rfl
  have h₁ := G.climbs (show 0 < G.w t u by rw [p.edge]; decide)
  have h₂ := H.climbs (show 0 < H.w v w by rw [q.edge]; decide)
  have h₃ : G.w u t = 0 := Nat.eq_zero_of_not_pos fun h => h₁.not_ge (G.climbs h).le
  have h₄ : H.w w v = 0 := Nat.eq_zero_of_not_pos fun h => h₂.not_ge (H.climbs h).le
  refine ⟨⟨f, ?_, ?_⟩, ht, hu⟩
  · intro x
    obtain ⟨(x|(_|_)), rfl⟩ := p.e.surjective x
    · rw [he]; exact (q.kind x).trans (p.kind x).symm
    · rw [he]; change H.K (q.e merge) = G.K (p.e merge)
      rw [q.fu, p.fu, q.bottom, p.bottom]
    rw [he]; change H.K (q.e fork) = G.K (p.e fork)
    rw [q.ft, p.ft, q.top, p.top]
  intro x y
  obtain ⟨i, rfl⟩ := p.e.surjective x
  obtain ⟨j, rfl⟩ := p.e.surjective y
  rw [he, he]
  have hh {Y : Net n} {a b : Y.V} (d : Extra P.V ≃ Y.V) (f : d fork = a) (g : d merge = b) :
      d (.inr true) = a ∧ d (.inr false) = b := ⟨f,g⟩
  obtain ⟨pf, pm⟩ := hh p.e p.ft p.fu
  obtain ⟨qf, qm⟩ := hh q.e q.ft q.fu
  have ho (x : P.V) : (Sum.inl x : Extra P.V) = old x := rfl
  rcases i with i|(_|_) <;> rcases j with j|(_|_) <;>
    simp only [pf, pm, qf, qm, ho, p.enterT, q.enterT, p.enterU, q.enterU,
      p.leaveT, q.leaveT, p.leaveU, q.leaveU, hz, h₃, h₄, p.edge, q.edge]
  exact Nat.add_right_cancel ((q.restore i j).trans (p.restore i j).symm)

end Undo

theorem undo {t u : G.V} (ht : G.K t = .tree) (hu : G.K u = .ret) (h : G.w t u = 1) :
    ∃ P : Net n, P.rank + 1 = G.rank ∧ ∃ a b c d, Nonempty (Undo G P t u a b c d) := by
  have top := G.climbs (by omega : 0 < G.w t u)
  have hne := ne_of_apply_ne G.height top.ne
  let X := {x : G.V // x ≠ t ∧ x ≠ u}
  have hz (x y : G.V) (hl : G.height y ≤ G.height x) : G.w x y = 0 :=
    Nat.eq_zero_of_not_pos fun hp => (G.climbs hp).not_ge hl
  have hs : ∑ x : X, G.w x.val t = 1 := by
    have e := G.col t
    rw [part_sum hne, hz _ _ le_rfl, hz _ _ top.le, ht] at e
    simpa [Kind.inn] using e
  have he : ∑ x : X, G.w u x.val = 1 := by
    have e := G.row u
    rw [part_sum hne, hz _ _ top.le, hz _ _ le_rfl, hu] at e
    simpa [Kind.out] using e
  have hs' : ∑ x : X, G.w t x.val = 1 := by
    have e := G.row t
    rw [part_sum hne, hz _ _ le_rfl, h, ht] at e
    simpa [Kind.out] using e
  have he' : ∑ x : X, G.w x.val u = 1 := by
    have e := G.col u
    rw [part_sum hne, h, hz _ _ le_rfl, hu] at e
    simpa [Kind.inn] using e
  obtain ⟨a, ha⟩ := unique_weight hs
  obtain ⟨b, hb⟩ := unique_weight hs'
  obtain ⟨c, hc⟩ := unique_weight he'
  obtain ⟨d, hd⟩ := unique_weight he
  let W (x y : X) := G.w x.val y.val + (point a x * point b y + point c x * point d y)
  have ext {k : Kind n} (hf : ∃! x, G.K x = k) (kt : k ≠ .tree) (ku : k ≠ .ret) :
      ∃! x : X, G.K x.val = k := by
    obtain ⟨x, hx, hx'⟩ := hf
    exact ⟨⟨x, by rintro rfl; exact kt (hx.symm.trans ht),
      by rintro rfl; exact ku (hx.symm.trans hu)⟩, hx, fun _ h => Subtype.ext (hx' _ h)⟩
  let P : Net n := {
    V := X
    K := fun x => G.K x.val
    w := W
    row := by
      intro x
      have hh := G.row x.val
      rw [part_sum hne, ha x, hc x] at hh
      simpa [W, sum_add_distrib, ← mul_sum] using hh
    col := by
      intro y
      have hh := G.col y.val
      rw [part_sum hne, hb y, hd y] at hh
      simpa [W, sum_add_distrib, ← sum_mul] using hh
    stem := ext G.stem (by simp) (by simp)
    leaves := fun i => ext (G.leaves i) (by simp) (by simp)
    acyclic := by
      refine ⟨fun x => G.height x.val, ?_⟩
      intro x y hxy
      unfold W at hxy
      rcases Nat.add_pos_iff_pos_or_pos.mp hxy with h₁|h₁
      · exact G.climbs h₁
      rcases Nat.add_pos_iff_pos_or_pos.mp h₁ with h₂|h₂
      · exact (G.climbs (show 0 < G.w x.val t by rw [ha]; exact Nat.pos_of_mul_pos_right h₂)).trans
          (G.climbs (by rw [hb]; exact Nat.pos_of_mul_pos_left h₂ : 0 < G.w t y.val))
      exact (G.climbs (show 0 < G.w x.val u by rw [hc]; exact Nat.pos_of_mul_pos_right h₂)).trans
        (G.climbs (by rw [hd]; exact Nat.pos_of_mul_pos_left h₂ : 0 < G.w u y.val)) }
  let f : Extra X → G.V
    | .inl x => x.val
    | .inr true => t
    | .inr false => u
  have bij : Function.Bijective f := by
    constructor
    · rintro (⟨x, h₁, h₂⟩ | (_|_)) (⟨y, h₃, h₄⟩ | (_|_)) <;>
        simp [f, Ne.symm hne, *] <;> grind
    intro x
    by_cases hl : x = t
    · exact ⟨fork, hl.symm⟩
    by_cases k : x = u
    · exact ⟨merge, k.symm⟩
    exact ⟨old ⟨x, hl, k⟩, rfl⟩
  have hcard : Fintype.card G.V = Fintype.card P.V + 2 := by
    simpa using part_sum (G := G) hne (fun _ => 1)
  rw [G.sizes.1, P.sizes.1] at hcard
  exact ⟨P, by omega, a, b, c, d, ⟨⟨Equiv.ofBijective f bij, rfl, rfl, ht, hu, h,
    fun _ => rfl, fun _ _ => rfl, ha, hb, hc, hd⟩⟩⟩

end Net

end
end FixedLeafSymmetry
