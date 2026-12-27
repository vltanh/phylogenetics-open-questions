module
public import RMNetwork.Trim
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RMNetwork
open Finset Filter
open scoped Classical

namespace Arbor

variable {X V W : Type} {A : Arbor X V} {B : Arbor X W} {u v w a b : V} {x y z : X}

private lemma trim_closed (h : A.Sound) (e : A.Reduce x y u v)
    (f : (A.trim x y u v).edge a b) :
    (A.trim x y u v).live a ∧ (A.trim x y u v).live b := by
  obtain ⟨ha,hb⟩ := h.closed f.1
  refine ⟨⟨ha,h.internal e.pair.1 f.1,h.internal e.pair.2.1 f.1⟩,hb,?_,?_⟩
  · intro eq
    exact f.2.1 ((h.tipStem e.pair.1 e.left).2 a (eq ▸ f.1))
  · intro eq
    exact f.2.2 ((h.tipStem e.pair.2.1 e.right).2 a (eq ▸ f.1))

private lemma trim_stem (s : A.Stem a b) (nu : a ≠ u) (nv : a ≠ v) :
    (A.trim x y u v).Stem a b :=
  ⟨⟨s.1,nu,nv⟩, fun c hc => s.2 c hc.1⟩

private lemma trim_incoming (h : A.Sound) (e : A.Reduce x y u v)
    (hb : (A.trim x y u v).live b) (apart : u ≠ v → b ≠ v)
    (edge : A.edge a b) : (A.trim x y u v).edge a b := by
  refine ⟨edge,?_⟩
  rcases e with ⟨rfl,c⟩ | c
  · have ne : a ≠ u := by
      intro eq
      subst a
      exact ((c.2.2 b).mp edge).elim hb.2.1 hb.2.2
    exact ⟨ne,ne⟩
  constructor
  · intro eq
    subst a
    exact ((c.2.1.2 b).mp edge).elim hb.2.1 (apart (h.ne c.2.1.right))
  · intro eq
    subst a
    obtain ⟨w,m⟩ := c.2.2.1
    obtain ⟨_,_,uniq⟩ := (h.join m).2
    exact hb.2.2 ((uniq _ edge).trans (uniq _ c.2.2.2).symm)

private lemma trim_base (h : A.Sound) (e : A.Reduce x y u v)
    (hb : (A.trim x y u v).live b) (apart : u ≠ v → b ≠ v)
    (base : A.Base b) : (A.trim x y u v).Base b := by
  rcases base with r | ⟨a,s⟩
  · exact .inl r
  have f := trim_incoming h e hb apart s.1
  exact .inr ⟨a,trim_stem s f.2.1 f.2.2⟩

private lemma left_leaf (h : A.Sound) (e : A.Reduce x y u v) :
    (A.trim x y u v).Leaf u := by
  have base : A.Base u := e.elim (fun c => (h.split c.2.2).1) (fun c => (h.split c.2.1).1)
  exact ⟨trim_base h e (e.kept h).1 (fun ne => ne) base,
    ⟨x,e.first,e.tx⟩,fun _ f => f.2.1 rfl⟩

private lemma right_leaf (h : A.Sound) (e : A.Reduce x y u v) :
    (A.trim x y u v).Leaf v := by
  by_cases eq : u = v
  · subst v
    exact left_leaf h e
  have hy := e.resolve_left (fun c => eq c.1)
  obtain ⟨a,m⟩ := hy.2.2.1
  refine ⟨.inr ⟨a,⟨m.right,m.1.symm,h.ne m.right⟩,?_⟩,
    ⟨y,e.second eq,e.ty⟩,fun _ f => f.2.2 rfl⟩
  exact fun b f => ((m.2 b).mp f.1).resolve_left f.2.1

private lemma old_leaf (h : A.Sound) (e : A.Reduce x y u v)
    (hz : A.used z) (nx : z ≠ x) (ny : z ≠ y) :
    (A.trim x y u v).live (A.tip z) ∧ (A.trim x y u v).Leaf (A.tip z) := by
  obtain ⟨hzl, base, _, childless⟩ := h.tips hz
  have keep : (A.trim x y u v).live (A.tip z) :=
    ⟨hzl,fun eq => nx (h.inj hz e.pair.1 eq), fun eq => ny (h.inj hz e.pair.2.1 eq)⟩
  exact ⟨keep,trim_base h e keep (fun _ => (h.internal hz e.right).symm) base,
    ⟨z,⟨hz,.inl ny⟩,by simp [trim,nx,ny]⟩,fun a f => childless a f.1⟩

private lemma trim_shape (h : A.Sound) (e : A.Reduce x y u v)
    (hw : (A.trim x y u v).live w) :
    (A.trim x y u v).Leaf w ∨ (A.trim x y u v).Split w ∨ (A.trim x y u v).Join w := by
  by_cases nu : w = u
  · subst w
    exact .inl (left_leaf h e)
  by_cases nv : w = v
  · subst w
    exact .inl (right_leaf h e)
  rcases h.shape hw.1 with ⟨_,⟨z,hz,rfl⟩,_⟩ | ⟨base,a,b,fork,stem⟩ | ⟨⟨a,b,m⟩,c,stem,uniq⟩
  · have nx : z ≠ x := by rintro rfl; exact hw.2.1 rfl
    have ny : z ≠ y := by rintro rfl; exact hw.2.2 rfl
    exact .inl (old_leaf h e hz nx ny).2
  · refine .inr (.inl ⟨trim_base h e hw (fun _ => nv) base, a,b,
      ⟨fork.1,?_⟩,trim_stem stem nu nv⟩)
    exact fun t => ⟨fun f => (fork.2 t).mp f.1, fun r => ⟨(fork.2 t).mpr r,nu,nv⟩⟩
  · refine .inr (.inr ⟨⟨a,b,m.1,?_⟩,c,trim_stem stem nu nv,fun d f => uniq d f.1⟩)
    exact fun t => ⟨fun f => (m.2 t).mp f.1,
      fun r => trim_incoming h e hw (fun _ => nv) ((m.2 t).mpr r)⟩

theorem trim_sound (h : A.Sound) (e : A.Reduce x y u v) : (A.trim x y u v).Sound := by
  refine ⟨⟨h.root,(h.tip_ne_root e.pair).symm,(h.tip_ne_root e.pair.symm).symm⟩,
    fun a f => h.source a f.1, fun f => trim_closed h e f, fun f => h.order f.1,
    fun f => trim_stem (h.child f.1) f.2.1 f.2.2, ?_, ?_, fun hw => trim_shape h e hw⟩
  · intro z hz
    by_cases nx : z = x
    · subst z
      rw [e.tx]
      exact ⟨(e.kept h).1,left_leaf h e⟩
    by_cases ny : z = y
    · subst z
      rw [e.ty]
      exact ⟨(e.kept h).2,right_leaf h e⟩
    simpa only [trim,ite_eq_right nx,ite_eq_right ny] using old_leaf h e hz.1 nx ny
  · intro i j hi hj eq
    have ui := h.internal hi.1 e.left
    have vi := h.internal hi.1 e.right
    have uj := h.internal hj.1 e.left
    have vj := h.internal hj.1 e.right
    have inj := h.inj hi.1 hj.1
    simp only [trim] at hi hj eq
    split_ifs at eq <;> grind

end Arbor
end RMNetwork
