module
public import RMNetwork.Trim
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RMNetwork
open Finset Filter
open scoped Classical

namespace Arbor

variable {X V W : Type} {A : Arbor X V} {B : Arbor X W} {u v w a b : V} {x y z : X}

private lemma trimLiveUnion (h : A.Sound) (e : A.Reduce x y u v) :
    insert (A.tip x) (insert (A.tip y) {a | (A.trim x y u v).live a}) = {a | A.live a} := by
  ext a
  simp only [Set.mem_insert_iff,Set.mem_ofPred_eq,trim]
  constructor
  · rintro (rfl|rfl|⟨ha,_⟩)
    · exact (h.tips e.pair.1).1
    · exact (h.tips e.pair.2.1).1
    · exact ha
  · intro ha
    by_cases hx : a = A.tip x
    · exact Or.inl hx
    by_cases hy : a = A.tip y
    · exact Or.inr (Or.inl hy)
    exact Or.inr (Or.inr ⟨ha,hx,hy⟩)

private lemma retainedEndpoints (h : A.Sound) (e : A.Reduce x y u v)
    (edge : (A.trim x y u v).edge a b) :
    (A.trim x y u v).live a ∧ (A.trim x y u v).live b := by
  obtain ⟨hab,hu,hv⟩ := edge
  obtain ⟨ha,hb⟩ := h.closed hab
  refine ⟨⟨ha,h.internal e.pair.1 hab,h.internal e.pair.2.1 hab⟩,hb,?_,?_⟩
  · rintro rfl
    exact hu ((h.tipStem e.pair.1 e.left).2 a hab)
  · rintro rfl
    exact hv ((h.tipStem e.pair.2.1 e.right).2 a hab)

private lemma edgeCases (h : A.Sound) (e : A.Reduce x y u v) (a b : V) :
    A.edge a b ↔ (A.trim x y u v).edge a b ∨
      (a = u ∧ b = A.tip x) ∨ (a = v ∧ b = A.tip y) ∨ (u ≠ v ∧ a = u ∧ b = v) := by
  constructor
  · intro hab
    by_cases hu : a = u
    · subst a
      rcases e with ⟨rfl,c⟩|c
      · rcases (c.2.2 b).mp hab with hx|hy
        · exact Or.inr (Or.inl ⟨rfl,hx⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨rfl,hy⟩))
      · rcases (c.2.1.2 b).mp hab with hx|hv
        · exact Or.inr (Or.inl ⟨rfl,hx⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨h.ne c.2.1.right,rfl,hv⟩))
    by_cases hv : a = v
    · subst a
      rcases e with ⟨eq,_⟩|c
      · exact (hu eq.symm).elim
      obtain ⟨p,merge⟩ := c.2.2.1
      obtain ⟨_,w,_,only⟩ := h.join merge
      exact Or.inr (Or.inr (Or.inl ⟨rfl,(only b hab).trans (only _ c.2.2.2).symm⟩))
    exact Or.inl ⟨hab,hu,hv⟩
  · rintro (kept|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨ne,rfl,rfl⟩)
    · exact kept.1
    · exact e.left
    · exact e.right
    · exact e.elim (fun c => (ne c.1).elim) (fun c => c.2.1.right)

private lemma extendBijection {i j : W} (h : A.Sound) (g : B.Sound)
    (e : A.Reduce x y u v) (d : B.Reduce x y i j) (f : V → W)
    (hf : Set.BijOn f {a | (A.trim x y u v).live a} {b | (B.trim x y i j).live b}) :
    ∃ F : V → W, Set.BijOn F {a | A.live a} {b | B.live b} ∧
      F (A.tip x) = B.tip x ∧ F (A.tip y) = B.tip y ∧
      ∀ a, (A.trim x y u v).live a → F a = f a := by
  let F (a : V) := if a = A.tip x then B.tip x else if a = A.tip y then B.tip y else f a
  have fx : F (A.tip x) = B.tip x := by simp [F]
  have fy : F (A.tip y) = B.tip y := by simp [F,(h.tip_ne e.pair).symm]
  have keep (a : V) (ha : (A.trim x y u v).live a) : F a = f a := by
    simp [F,ha.2.1,ha.2.2]
  refine ⟨F,?_,fx,fy,keep⟩
  have extY := (hf.congr (f₂ := F) (fun a ha => (keep a ha).symm)).insert
    (a := A.tip y) (by rw [fy]; exact fun bad => bad.2.2 rfl)
  have extX := extY.insert (a := A.tip x) (by
    rw [fx,fy]
    rintro (bad|bad)
    · exact g.tip_ne d.pair bad
    · exact bad.2.1 rfl)
  rwa [fx,fy,trimLiveUnion h e,trimLiveUnion g d] at extX

private lemma preserveRetained {i j : W} (h : A.Sound) (g : B.Sound)
    (e : A.Reduce x y u v) (d : B.Reduce x y i j) (f F : V → W)
    (fx : F (A.tip x) = B.tip x) (fy : F (A.tip y) = B.tip y)
    (keep : ∀ a, (A.trim x y u v).live a → F a = f a)
    (iso : ∀ a b, (A.trim x y u v).live a → (A.trim x y u v).live b →
      ((A.trim x y u v).edge a b ↔ (B.trim x y i j).edge (f a) (f b)))
    (ha : A.live a) (hb : A.live b) :
    (A.trim x y u v).edge a b ↔ (B.trim x y i j).edge (F a) (F b) := by
  have reflect (z : V) (hz : A.live z) (hz' : (B.trim x y i j).live (F z)) :
      (A.trim x y u v).live z :=
    ⟨hz,fun hx => hz'.2.1 ((congrArg F hx).trans fx),fun hy => hz'.2.2 ((congrArg F hy).trans fy)⟩
  constructor
  · intro edge
    obtain ⟨ka,kb⟩ := retainedEndpoints h e edge
    rw [keep a ka,keep b kb]
    exact (iso _ _ ka kb).mp edge
  · intro edge
    obtain ⟨la,lb⟩ := retainedEndpoints g d edge
    have ka := reflect a ha la
    have kb := reflect b hb lb
    rw [keep a ka,keep b kb] at edge
    exact (iso _ _ ka kb).mpr edge

theorem extend_match {i j : W} (h : A.Sound) (g : B.Sound)
    (e : A.Reduce x y u v) (d : B.Reduce x y i j) (kind : u = v ↔ i = j)
    (matchTrim : (A.trim x y u v).Match (B.trim x y i j)) : A.Match B := by
  obtain ⟨f,hf,tips,iso⟩ := matchTrim
  obtain ⟨F,bij,fx,fy,keep⟩ := extendBijection h g e d f hf
  obtain ⟨ku,kv⟩ := e.kept h
  have fu : F u = i := by
    have eq := tips x e.first
    rw [e.tx,d.tx] at eq
    exact (keep u ku).trans eq
  have fv : F v = j := by
    by_cases same : u = v
    · exact (congrArg F same.symm).trans (fu.trans (kind.mp same))
    have eq := tips y (e.second same)
    rw [e.ty,d.ty] at eq
    exact (keep v kv).trans eq
  refine ⟨F,bij,?_,?_⟩
  · intro z hz
    by_cases zx : z = x
    · exact zx.symm ▸ fx
    by_cases zy : z = y
    · exact zy.symm ▸ fy
    have kz : (A.trim x y u v).live (A.tip z) :=
      ⟨(h.tips hz).1,h.tip_ne ⟨hz,e.pair.1,zx⟩,h.tip_ne ⟨hz,e.pair.2.1,zy⟩⟩
    rw [keep _ kz]
    simpa [trim,zx,zy] using tips z ⟨hz,Or.inl zy⟩
  · intro a b ha hb
    have eq (z w : V) (hz : A.live z) (hw : A.live w) : z = w ↔ F z = F w :=
      ⟨congrArg F,bij.injOn hz hw⟩
    rw [edgeCases h e,edgeCases g d,preserveRetained h g e d f F fx fy keep iso ha hb,
      eq a u ha ku.1,eq a v ha kv.1,eq b v hb kv.1,
      eq b (A.tip x) hb (h.tips e.pair.1).1,eq b (A.tip y) hb (h.tips e.pair.2.1).1,
      show u ≠ v ↔ i ≠ j from not_congr kind,fx,fy,fu,fv]

end Arbor
end RMNetwork
