module

public import NearStack.RecMatch

set_option autoImplicit false

@[expose] public section

namespace NearStackProof
open NearStack Relation Finset
namespace Recognition

variable {N M : Network} {A B : Finset Arc} {p q r t u v w x y z a b c d g i j : ℤ} {W : Finset ℤ}

abbrev Change (A B : Finset Arc) (r : ℤ) :=
  ∀ x y, y ≠ r → (rel B x y ↔ rel A x y)

lemma Change.rev (ch : Change A B r) : Change B A r :=
  fun _ _ hn => (ch _ _ hn).symm

lemma Change.inside (ch : Change A B r) (hN : N.Normal) (ha : N.Switching A)
    (hv : R A r v) (h : R A v x) : R B v x := by
  induction h with
  | refl => exact .refl
  | @tail i j h e ih =>
    have ne : j ≠ r := by
      intro he
      subst j
      exact hN.2.2.1 r (strict_tail (reach_lift ha.1 (hv.trans h)) (ha.1 e))
    exact ih.tail ((ch _ _ ne).mpr e)

lemma Change.below (ch : Change A B r) (hN : N.Normal) (ha : N.Switching A)
    (hb : N.Switching B) (x : ℤ) : R A r x ↔ R B r x :=
  ⟨ch.inside hN ha .refl,ch.rev.inside hN hb .refl⟩

lemma Change.outside (ch : Change A B r) (hx : ¬ R A r x)
    (h : R A v x) : R B v x := by
  induction h with
  | refl => exact .refl
  | @tail i j _ e ih =>
    exact (ih (fun t => hx (t.tail e))).tail ((ch _ _ (fun h => hx (h ▸ .refl))).mpr e)

lemma Change.blocked (ch : Change A B r) (hN : N.Normal) (ha : N.Switching A)
    (hb : N.Switching B) (m : Block A a y c u) (k : Block B a u c y) :
    (R A r a ∨ R A r y ∨ R A r u) ∧ ¬ (R A r a ∧ R A r u) := by
  obtain ⟨v,va,vy,_,vu⟩ := m
  constructor
  · by_contra! h
    obtain ⟨ea,ey,eu⟩ := h
    have t := k.group hN hb (ch.outside ea va) (Or.inr (ch.outside ey vy))
    exact vu (ch.rev.outside (mt (ch.below hN ha hb u).mpr eu) t)
  rintro ⟨ra,ru⟩
  have rv := (common_end hN ha ra va).resolve_right (fun vr => vu (vr.trans ru))
  have t := k.group hN hb (ch.inside hN ha rv va) (Or.inr (ch.inside hN ha rv vy))
  exact vu (ch.rev.inside hN hb ((ch.below hN ha hb v).mp rv) t)

lemma match_step (hN : N.Normal) (ha : N.Switching A) (hb : N.Switching B)
    (ch : Change A B r) (m : Match A a c y u) (k : Match B a c u y) : False := by
  have h1 := ch.blocked hN ha hb m.1 k.1
  have h2 := ch.blocked hN ha hb m.2 k.2
  have h3 := ch.blocked hN ha hb (Block.flip m.1) (Block.flip k.2)
  have h4 := ch.blocked hN ha hb (Block.flip m.2) (Block.flip k.1)
  have h5 := (ch.rev.blocked hN hb ha k.1 m.1).2
  have h6 := (ch.rev.blocked hN hb ha k.2 m.2).2
  rw [← ch.below hN ha hb a,← ch.below hN ha hb y] at h5
  rw [← ch.below hN ha hb c,← ch.below hN ha hb u] at h6
  have h7 := m.1.group hN ha (v:=r)
  have h8 := (Block.flip m.1).group hN ha (v:=r)
  grind only

lemma Four.invariant (h : Four N a c y u) (hN : N.Normal) (ha : N.Switching A)
    (hb : N.Switching B) (m : Match A a c y u) : Match B a c y u := by
  refine switch_induction hN ha hb (fun C => Match C a c y u) m ?_
  intro C D r hc hd e mc
  exact (h.matching hN hd).resolve_right (match_step hN hc hd e mc)

end Recognition

open Recognition

/-- `lem:rigid` The forbidden resolutions force one pairing of the quartet in all switchings. -/
theorem quartet_rigidity (N : Network) (hN : N.Normal) (a c y u : ℤ)
    (h : NearStackProof.Recognition.Four N a c y u)
    (h₁ : NearStackProof.Recognition.Pair N a y u)
    (h₂ : NearStackProof.Recognition.Pair N a u y) : False := by
  obtain ⟨A,ha,v,va,vy,vu⟩ := h₁
  obtain ⟨B,hb,w,wa,wu,wy⟩ := h₂
  have ma : Match A a c y u :=
    (h.matching hN ha).resolve_right fun k => vu (Block.group hN ha k.1 va (Or.inr vy))
  exact wy (Block.group hN hb (h.invariant hN ha hb ma).1 wa (Or.inr wu))

end NearStackProof
