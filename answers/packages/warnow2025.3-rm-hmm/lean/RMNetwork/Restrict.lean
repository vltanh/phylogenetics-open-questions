module
public import RMNetwork.Profile
public import RMNetwork.Prune
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RMNetwork
open Finset Filter
open scoped Classical

namespace Arbor

variable {X V W : Type} {A : Arbor X V} {B : Arbor X W} {u v w a b : V} {x y z : X}

private lemma extend_pick {P : V → V} (e : A.Reduce x y u v)
    (p : (A.trim x y u v).Pick P) :
    ∃ Q, A.Pick Q ∧ ∀ a, (A.trim x y u v).live a → Q a = P a := by
  let Q (a : V) := if a = A.tip x then u else if a = A.tip y then v else P a
  have eq (a) (ha : (A.trim x y u v).live a) : Q a = P a := by
    simp [Q,ha.2.1,ha.2.2]
  refine ⟨Q,?_,eq⟩
  intro a ha ne
  by_cases hx : a = A.tip x
  · subst a
    simpa [Q] using e.left
  by_cases hy : a = A.tip y
  · subst a
    simpa [Q,hx] using e.right
  have live : (A.trim x y u v).live a := ⟨ha,hx,hy⟩
  rw [eq a live]
  exact (p a live ne).1

private lemma trim_allowed {P : V → V} (h : A.Sound) (e : A.Reduce x y u v) (p : A.Pick P) :
    (A.trim x y u v).Pick P ↔ A.length P x y ≠ 3 := by
  have eq : A.length P x y = 3 ↔
      (A.edge u v ∧ P v = u) ∨ (A.edge v u ∧ P u = v) := by
    rw [equation h p e.pair, p.stem h (h.tipStem e.pair.1 e.left),
      p.stem h (h.tipStem e.pair.2.1 e.right),
      ← one_iff h p (h.closed e.left).1 (h.closed e.right).1]
    omega
  rw [ne_eq,eq]
  constructor
  · rintro q (⟨f,hu⟩|⟨f,hv⟩)
    · exact (q v (e.kept h).2 (h.ne_root f)).2.1 hu
    · exact (q u (e.kept h).1 (h.ne_root f)).2.2 hv
  intro bad a ha ne
  have edge := p a ha.1 ne
  refine ⟨edge,?_⟩
  rcases e with ⟨rfl,c⟩|c
  · have nu : P a ≠ u := by
      intro ep
      rw [ep] at edge
      exact ((c.2.2 a).mp edge).elim ha.2.1 ha.2.2
    exact ⟨nu,nu⟩
  constructor
  · intro ep
    rw [ep] at edge
    have ea := ((c.2.1.2 a).mp edge).resolve_left ha.2.1
    subst a
    exact bad (.inl ⟨edge,ep⟩)
  · intro ep
    rw [ep] at edge
    obtain ⟨b,m⟩ := c.2.2.1
    obtain ⟨_,_,uniq⟩ := (h.join m).2
    exact ha.2.2 ((uniq _ edge).trans (uniq _ c.2.2.2).symm)

private lemma trim_peel {P : V → V} (h : A.Sound) (e : A.Reduce x y u v)
    (p : A.Pick P) (hz : A.used z) (ha : A.live a) (ne : A.tip z ≠ a) :
    A.dist P (A.tip z) a =
      A.dist P ((A.trim x y u v).tip z) a + (if z = x ∨ z = y then 1 else 0) := by
  by_cases hx : z = x
  · subst z
    rw [peel_tip h p hz ha ne, p.stem h (h.tipStem hz e.left), e.tx, ite_eq_left (.inl rfl)]
  by_cases hy : z = y
  · subst z
    rw [peel_tip h p hz ha ne, p.stem h (h.tipStem hz e.right), e.ty, ite_eq_left (.inr rfl)]
  simp [trim,hx,hy]

private lemma trim_lengths {P Q : V → V} {l t : X} (h : A.Sound) (e : A.Reduce x y u v)
    (p : A.Pick P) (q : (A.trim x y u v).Pick Q)
    (same : ∀ a, (A.trim x y u v).live a → P a = Q a)
    (m : (A.trim x y u v).Pair l t) :
    A.length P l t = (A.trim x y u v).length Q l t +
      (if t = x ∨ t = y then 1 else 0) + (if l = x ∨ l = y then 1 else 0) := by
  have ht := trim_sound h e
  have la := (ht.tips m.1).1
  have lb := (ht.tips m.2.1).1
  have pair : A.Pair l t := ⟨m.1.1,m.2.1.1,m.2.2⟩
  have apart : A.tip t ≠ (A.trim x y u v).tip l := by
    by_cases hx : l = x
    · subst l
      rw [e.tx]
      exact (h.internal pair.2.1 e.left).symm
    by_cases hy : l = y
    · subst l
      rw [e.ty]
      exact (h.internal pair.2.1 e.right).symm
    simpa [trim,hx,hy] using (h.tip_ne pair).symm
  have eq := restrict h ht p q (fun _ hb => hb.1) rfl (fun c hc _ => same c hc) la lb
  rw [length, length, trim_peel h e p pair.1 (h.tips pair.2.1).1 (h.tip_ne pair),
    symm h p la.1 (h.tips pair.2.1).1, trim_peel h e p pair.2.1 la.1 apart,
    symm h p lb.1 la.1, eq]

private lemma trim_labels {i j : W} (s : A.Same B 1 1) (kind : u = v ↔ i = j)
    (l : X) : (A.trim x y u v).used l ↔ (B.trim x y i j).used l := by
  simp only [trim, s.labels, ne_eq, kind]

private lemma trim_covers {i j : W} (h : A.Sound) (g : B.Sound)
    (e : A.Reduce x y u v) (d : B.Reduce x y i j) (kind : u = v ↔ i = j)
    (s : A.Same B 1 1) :
    (A.trim x y u v).Covers (B.trim x y i j) 1 1 := by
  intro P p
  obtain ⟨R,r,eq⟩ := extend_pick e p
  have rr : (A.trim x y u v).Pick R := by
    intro a ha ne
    rw [eq a ha]
    exact p a ha ne
  obtain ⟨Q,q,matchLen⟩ := s.find r
  have qq : (B.trim x y i j).Pick Q := by
    rw [trim_allowed g d q, ← matchLen x y e.pair]
    exact (trim_allowed h e r).mp rr
  refine ⟨Q,qq,?_⟩
  intro l t m
  have m' : (B.trim x y i j).Pair l t :=
    ⟨(trim_labels s kind l).mp m.1, (trim_labels s kind t).mp m.2.1, m.2.2⟩
  have a := matchLen l t ⟨m.1.1,m.2.1.1,m.2.2⟩
  rw [trim_lengths h e r p eq m, trim_lengths g d q qq (fun _ _ => rfl) m'] at a
  rw [Nat.add_right_cancel (Nat.add_right_cancel a)]

theorem trim_same {i j : W} (h : A.Sound) (g : B.Sound)
    (e : A.Reduce x y u v) (d : B.Reduce x y i j) (kind : u = v ↔ i = j)
    (s : A.Same B 1 1) :
    (A.trim x y u v).Same (B.trim x y i j) 1 1 := by
  exact ⟨trim_labels s kind, trim_covers h g e d kind s,
    trim_covers g h d e kind.symm s.symm⟩

end Arbor
end RMNetwork
