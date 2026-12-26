module
public import RMNetwork.Profile
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RMNetwork
open Finset Filter
open scoped Classical

namespace Arbor

variable {X V W : Type} {A : Arbor X V} {B : Arbor X W} {u v w a b : V} {x y z : X}

variable {P Q : V → V}

lemma length_symm (h : A.Sound) (p : A.Pick P) (m : A.Pair x y) :
    A.length P x y = A.length P y x := symm h p (h.tips m.1).1 (h.tips m.2.1).1

lemma two (h : A.Sound) (p : A.Pick P) (m : A.Pair x y) :
    A.length P x y = 2 ↔ ∃ u, A.Cherry x y u := by
  rw [equation h p m,Nat.add_eq_right,zero_iff h p (h.closed (p.tip h m)).1
    (h.closed (p.tip h m.symm)).1]
  constructor
  · intro eq
    exact ⟨_,m,h.fork (p.tip h m) (eq.symm ▸ p.tip h m.symm) (h.tip_ne m)⟩
  · rintro ⟨u,_,f⟩
    rw [p.stem h (h.tipStem m.1 f.left),p.stem h (h.tipStem m.2.1 f.right)]

lemma three (h : A.Sound) (p : A.Pick P) (m : A.Pair x y)
    (ex : A.edge u (A.tip x)) (ey : A.edge v (A.tip y)) :
    A.length P x y = 3 ↔ (A.edge u v ∧ P v = u) ∨ (A.edge v u ∧ P u = v) := by
  rw [equation h p m,p.stem h (h.tipStem m.1 ex),p.stem h (h.tipStem m.2.1 ey),
    ← one_iff h p (h.closed ex).1 (h.closed ey).1]
  omega

lemma Hybrid.short_iff (c : A.Hybrid x y u v) (h : A.Sound) (p : A.Pick P) :
    A.length P x y = 3 ↔ P v = u := by
  rw [three h p c.1 c.2.1.left c.2.2.2]
  constructor
  · rintro (⟨_,eq⟩|⟨e,_⟩)
    · exact eq
    · exact ((h.order e).not_ge (h.order c.2.1.right).le).elim
  · exact fun eq => .inl ⟨c.2.1.right,eq⟩

lemma Hybrid.varies (c : A.Hybrid x y u v) (h : A.Sound) : A.Varies x y := by
  obtain ⟨P,p⟩ := h.pick
  obtain ⟨b,f⟩ := c.2.2.1
  have l := p.change f.left
  have r := p.change f.right
  refine ⟨c.1,⟨_,l,(c.short_iff h l).mpr (Function.update_self ..)⟩,
    ⟨_,r,fun d => f.1 ?_⟩⟩
  exact ((c.short_iff h r).mp d).symm.trans (Function.update_self ..)

lemma Sound.merge (h : A.Sound) (e : A.edge u v) (f : A.edge w v) (ne : u ≠ w) :
    A.Merge u w v := by
  have bad (base : A.Base v) : False := ne ((h.stem f base).2 _ e)
  rcases h.shape (h.closed e).2 with l|s|⟨⟨a,b,m⟩,_⟩
  · exact (bad l.1).elim
  · exact (bad s.1).elim
  rcases (m.2 _).mp e with rfl|rfl <;> rcases (m.2 _).mp f with rfl|rfl <;>
    first | exact m | exact m.symm | exact (ne rfl).elim

lemma directed (h : A.Sound) (m : A.Pair x y) (q : A.Pick Q)
    (ex : A.edge u (A.tip x)) (ey : A.edge v (A.tip y))
    (e : A.edge u v) (l : A.length Q x y ≠ 3) : A.Hybrid x y u v := by
  have f := q v (h.closed e).2 (h.ne_root e)
  have ne : u ≠ Q v := fun eq => l ((three h q m ex ey).mpr (.inl ⟨e,eq.symm⟩))
  exact ⟨m,h.fork ex e (h.internal m.1 ey).symm,⟨_,h.merge e f ne⟩,ey⟩

lemma Varies.oriented (s : A.Varies x y) (h : A.Sound) :
    (∃ u v, A.Hybrid x y u v) ∨ (∃ u v, A.Hybrid y x u v) := by
  obtain ⟨m,⟨P,p,dp⟩,⟨Q,q,dq⟩⟩ := s
  have ex := p.tip h m
  have ey := p.tip h m.symm
  rcases (three h p m ex ey).mp dp with l|r
  · exact .inl ⟨_,_,directed h m q ex ey l.1 dq⟩
  · exact .inr ⟨_,_,directed h m.symm q ey ex r.1 (by rwa [length_symm h q m.symm])⟩

lemma Same.varies (s : A.Same B 1 1) (t : A.Varies x y) : B.Varies x y := by
  obtain ⟨m,⟨P,p,dp⟩,⟨Q,q,dq⟩⟩ := t
  obtain ⟨U,u,eu⟩ := s.find p
  obtain ⟨T,t,et⟩ := s.find q
  exact ⟨s.pair m,⟨U,u,(eu x y m).symm.trans dp⟩,⟨T,t,(et x y m) ▸ dq⟩⟩

lemma Hybrid.asymmetry (c : A.Hybrid x y u v) (h : A.Sound) (p : A.Pick P)
    (d : A.length P x y = 3) (mx : A.Pair x z) (my : A.Pair y z) :
    A.length P y z = A.length P x z + 1 := by
  obtain ⟨b,m⟩ := c.2.2.1
  obtain ⟨_,w,_,only⟩ := h.join m
  have lv := (h.closed m.left).2
  have lz := (h.tips mx.2.1).1
  have off : ¬Relation.ReflTransGen A.edge v (A.tip z) := by
    intro t
    rcases t.cases_head with eq|⟨k,e,s⟩
    · exact h.internal mx.2.1 c.2.2.2 eq
    · rw [(only k e).trans (only _ c.2.2.2).symm] at s
      rcases s.cases_head with eq|⟨j,ej,_⟩
      · exact h.tip_ne my eq
      · exact (h.tips my.1).2.2.2 _ ej
  rw [length,length,peel_tip h p mx.1 lz (h.tip_ne mx),
    peel_tip h p my.1 lz (h.tip_ne my),
    p.stem h (h.tipStem mx.1 c.2.1.left),p.stem h (h.tipStem my.1 c.2.2.2),
    peel h p lv lz off,(c.short_iff h p).mp d]

lemma Same.hybrid [Fintype V] (s : A.Same B 1 1) (h : A.Sound) (g : B.Sound)
    (c : A.Hybrid x y u v) : ∃ i j, B.Hybrid x y i j := by
  have t := c.varies h
  rcases (s.varies t).oriented g with good|⟨i,j,bad⟩
  · exact good
  obtain ⟨a,m⟩ := c.2.2.1
  obtain ⟨z,hz,zx,zy⟩ := h.other m c.2.2.2 x
  have mx : A.Pair x z := ⟨c.1.1,hz,zx.symm⟩
  have my : A.Pair y z := ⟨c.1.2.1,hz,zy.symm⟩
  obtain ⟨P,p,d⟩ := t.2.1
  obtain ⟨Q,q,eq⟩ := s.find p
  have db := (length_symm g q bad.1).trans ((eq _ _ c.1).symm.trans d)
  have f := bad.asymmetry g q db (s.pair my) (s.pair mx)
  rw [← eq _ _ mx, ← eq _ _ my,c.asymmetry h p d mx my] at f
  omega

lemma Same.reduce [Fintype V] (s : A.Same B 1 1) (h : A.Sound) (g : B.Sound)
    (e : A.Reduce x y u v) : ∃ i j, B.Reduce x y i j ∧ (u = v ↔ i = j) := by
  rcases e with ⟨rfl,c⟩|c
  · obtain ⟨P,p⟩ := h.pick
    obtain ⟨Q,q,eq⟩ := s.find p
    have d := (eq _ _ c.1).symm.trans ((two h p c.1).mpr ⟨_,c⟩)
    obtain ⟨i,f⟩ := (two g q (s.pair c.1)).mp d
    exact ⟨i,i,.inl ⟨rfl,f⟩,iff_of_true rfl rfl⟩
  · obtain ⟨i,j,d⟩ := s.hybrid h g c
    exact ⟨i,j,.inr d,iff_of_false (h.ne c.2.1.right) (g.ne d.2.1.right)⟩

end Arbor
end RMNetwork
