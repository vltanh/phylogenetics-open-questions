module

public import FixedLeafSymmetry.Arc

set_option autoImplicit false

@[expose] public section

namespace FixedLeafSymmetry
open Finset Relation

noncomputable section

open scoped Classical

variable {n : ℕ}

namespace Net

variable {G : Net n}

variable {H P Q : Net n}

theorem forced {X : Type} [Fintype X] {w : X → ℕ} {a : X}
    (h : ∑ x, w x ≤ 2) (ha : w a = 2) : ∀ x, w x = 2 * point a x := by
  have hle (i) (_ : i ∈ (univ : Finset X)) : 2 * point a i ≤ w i := by
    by_cases he : a = i
    · subst i; simp [ha]
    simp [point_ne he]
  exact fun x => ((sum_eq_sum_iff_of_le hle).mp
    (le_antisymm (sum_le_sum hle) (by simpa [← mul_sum] using h)) x (mem_univ _)).symm

/-- Collapsing parallel arcs removes their splitter and reticulation. The remaining
vertices embed by `e` and the contracted arc joins `a` to `b`. -/
structure Peel (G P : Net n) (t u : G.V) (a b : P.V) where
  e : P.V ↪ G.V
  omitT (x) : e x ≠ t
  omitU (x) : e x ≠ u
  cover (x) : (∃ v, e v = x) ∨ x = t ∨ x = u
  twice : G.w t u = 2
  kinds (x) : G.K (e x) = P.K x
  restore (x y) : G.w (e x) (e y) + point a x * point b y = P.w x y
  first (x) : G.w (e x) t = point a x
  last (x) : G.w u (e x) = point b x

theorem double_type {t u : G.V} (h : G.w t u = 2) :
    G.K t = .tree ∧ G.K u = .ret ∧ t ≠ u := by
  have h₁ := G.w_le_row t u
  have h₂ := G.w_le_col t u
  rw [h] at h₁ h₂
  refine ⟨?_, ?_, ne_of_apply_ne G.height (G.climbs (by omega : 0 < G.w t u)).ne⟩
  · cases hk : G.K t <;> simp [hk, Kind.out] at h₁ ⊢
  cases hk : G.K u <;> simp [hk, Kind.inn] at h₂ ⊢

theorem part_sum {t u : G.V} (hne : t ≠ u) (w : G.V → ℕ) :
    ∑ i, w i = ∑ x : {x // x ≠ t ∧ x ≠ u}, w x.val + (w t + w u) := by
  let f : Extra {x // x ≠ t ∧ x ≠ u} → G.V
    | .inl x => x.val
    | .inr true => t
    | .inr false => u
  have bij : Function.Bijective f := by
    constructor
    · rintro (⟨x, h₁, h₂⟩ | (_|_)) (⟨y, h₃, h₄⟩ | (_|_)) <;>
        simp [f, Ne.symm hne, *] <;> grind
    intro x
    by_cases h : x = t
    · exact ⟨fork, h.symm⟩
    by_cases k : x = u
    · exact ⟨merge, k.symm⟩
    exact ⟨old ⟨x, h, k⟩, rfl⟩
  have h := Fintype.sum_bijective f bij (fun x => w (f x)) w (fun _ => rfl)
  rw [sum_extra] at h
  exact h.symm

theorem peel {t u : G.V} (h : G.w t u = 2) :
    ∃ P : Net n, P.rank + 1 = G.rank ∧ ∃ a b, Nonempty (Peel G P t u a b) := by
  obtain ⟨ht, hu, hne⟩ := double_type h
  let X := {x : G.V // x ≠ t ∧ x ≠ u}
  have top := G.climbs (by omega : 0 < G.w t u)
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
  obtain ⟨a, ha⟩ := unique_weight hs
  obtain ⟨b, hb⟩ := unique_weight he
  let W (x y : X) := G.w x.val y.val + point a x * point b y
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
      rw [part_sum hne, ha x, forced (G.col_le u) h x.val, point_ne x.property.1.symm] at hh
      simpa [W, sum_add_distrib, ← mul_sum] using hh
    col := by
      intro y
      have hh := G.col y.val
      rw [part_sum hne, hb y, forced (G.row_le t) h y.val, point_ne y.property.2.symm] at hh
      simpa [W, sum_add_distrib, ← sum_mul] using hh
    stem := ext G.stem (by simp) (by simp)
    leaves := fun i => ext (G.leaves i) (by simp) (by simp)
    acyclic := by
      refine ⟨fun x => G.height x.val, ?_⟩
      intro x y hxy
      rcases Nat.add_pos_iff_pos_or_pos.mp hxy with h₁|h₁
      · exact G.climbs h₁
      have hl := Nat.pos_of_mul_pos_left h₁
      have hr := Nat.pos_of_mul_pos_right h₁
      exact (G.climbs (by rwa [ha x] : 0 < G.w x.val t)).trans
        (top.trans (G.climbs (by rwa [hb y] : 0 < G.w u y.val))) }
  have hcard : Fintype.card G.V = Fintype.card P.V + 2 := by
    simpa using part_sum (G := G) hne (fun _ => 1)
  rw [G.sizes.1, P.sizes.1] at hcard
  exact ⟨P, by omega, a, b,
    ⟨⟨⟨Subtype.val, Subtype.val_injective⟩, fun x => x.property.1, fun x => x.property.2,
      fun x => by
        by_cases h₁ : x = t
        · exact .inr (.inl h₁)
        by_cases h₂ : x = u
        · exact .inr (.inr h₂)
        exact .inl ⟨⟨x, h₁, h₂⟩, rfl⟩,
      h, fun _ => rfl, fun _ _ => rfl, ha, hb⟩⟩⟩

namespace Peel

variable {t u : G.V} {v w : H.V} {a b : P.V}

def rebase (d : Peel G P t u a b) (q : P.Iso Q) : Peel G Q t u (q.f a) (q.f b) where
  e := q.f.symm.toEmbedding.trans d.e
  omitT x := d.omitT _
  omitU x := d.omitU _
  cover x := (d.cover x).imp_left fun ⟨y, h⟩ => ⟨q.f y, by simpa using h⟩
  twice := d.twice
  kinds x := (d.kinds _).trans (q.symm.kind x)
  restore x y := by
    simpa [point, q.f.eq_symm_apply] using
      (d.restore (q.f.symm x) (q.f.symm y)).trans (q.symm.arc x y)
  first x := by simpa [point, q.f.eq_symm_apply] using d.first (q.f.symm x)
  last x := by simpa [point, q.f.eq_symm_apply] using d.last (q.f.symm x)

theorem edge (d : Peel G P t u a b) : (a,b) ∈ P.edges := by
  have h := d.restore a b
  simp at h
  simp [← h]

theorem sole (d : Peel G P t u a b) (h : G.doubles.card ≤ 1) (x y : P.V)
    (hd : P.w x y = 2) : x = a ∧ y = b := by
  have hn : G.w (d.e x) (d.e y) ≠ 2 := fun he =>
    d.omitT x (congrArg Prod.fst (card_le_one.mp h (d.e x, d.e y)
      ((mem_doubles _).mpr he) (t,u) ((mem_doubles _).mpr d.twice)))
  have hh := d.restore x y
  unfold point at hh
  split_ifs at hh <;> simp_all

def lift (d : Peel G P t u a b) : Extra P.V ≃ G.V :=
  let f : Extra P.V → G.V
    | .inl x => d.e x
    | .inr true => t
    | .inr false => u
  Equiv.ofBijective f (by
    obtain ⟨_, _, htu⟩ := double_type d.twice
    constructor
    · rintro (x|(_|_)) (y|(_|_)) <;>
        simp [f, htu, Ne.symm htu, d.omitT, d.omitU, Ne.symm (d.omitT _), Ne.symm (d.omitU _)]
    intro x
    rcases d.cover x with (⟨z,h⟩|h|h)
    · exact ⟨old z, h⟩
    · exact ⟨fork, h.symm⟩
    exact ⟨merge, h.symm⟩)

theorem iso (d : Peel G P t u a b) (c : Peel H P v w a b) :
    ∃ e : G.Iso H, e.f t = v ∧ e.f u = w := by
  let f := d.lift.symm.trans c.lift
  have fe (x) : f (d.e x) = c.e x :=
    show c.lift (d.lift.symm (d.lift (old x))) = c.lift (old x) by simp
  have ft : f t = v :=
    show c.lift (d.lift.symm (d.lift fork)) = c.lift fork by simp
  have fu : f u = w :=
    show c.lift (d.lift.symm (d.lift merge)) = c.lift merge by simp
  obtain ⟨ht, hu, hn⟩ := double_type d.twice
  obtain ⟨hv, hw, hm⟩ := double_type c.twice
  refine ⟨⟨f, ?_, ?_⟩, ft, fu⟩
  · intro x
    rcases d.cover x with (⟨z,rfl⟩|rfl|rfl) <;> simp [fe, ft, fu, ht, hu, hv, hw, c.kinds, d.kinds]
  intro x y
  rcases d.cover x with (⟨i,hx⟩|hx|hx) <;> rcases d.cover y with (⟨j,hy⟩|hy|hy) <;>
    subst x y <;>
    simp only [fe, ft, fu]
  · exact Nat.add_right_cancel ((c.restore i j).trans (d.restore i j).symm)
  · rw [d.first, c.first]
  · rw [forced (G.col_le u) d.twice, forced (H.col_le w) c.twice,
      point_ne (d.omitT _).symm, point_ne (c.omitT _).symm]
  · rw [forced (G.row_le t) d.twice, forced (H.row_le v) c.twice,
      point_ne (d.omitU _).symm, point_ne (c.omitU _).symm]
  · rw [forced (G.row_le t) d.twice, forced (H.row_le v) c.twice,
      point_ne hn.symm, point_ne hm.symm]
  · rw [d.twice, c.twice]
  · rw [d.last, c.last]
  · have hz := G.climbs (show 0 < G.w t u by rw [d.twice]; decide)
    have hz' := H.climbs (show 0 < H.w v w by rw [c.twice]; decide)
    exact (Nat.eq_zero_of_not_pos fun hp => hz'.not_ge (H.climbs hp).le).trans
      (Nat.eq_zero_of_not_pos fun hp => hz.not_ge (G.climbs hp).le).symm
  rw [forced (G.col_le u) d.twice, forced (H.col_le w) c.twice, point_ne hn, point_ne hm]

end Peel

end Net

end
end FixedLeafSymmetry
