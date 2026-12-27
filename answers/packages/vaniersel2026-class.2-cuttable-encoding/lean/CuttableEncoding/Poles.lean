module

public import CuttableEncoding.PoleDefs
public import CuttableEncoding.Orientation

set_option autoImplicit false

@[expose] public section

namespace CuttableEncodingProof

open CuttableEncoding

namespace Expand

open Kernel Poles

variable {V W X I : Type} {K : Kernel V I} {J : Kernel W I}
  {P Q : Poles X} {tag : X → I} {e : V ≃ W} {f : I → Bool}

structure Fit (K : Kernel V I) (J : Kernel W I) (P Q : Poles X) (tag : X → I)
    (e : V ≃ W) (f : I → Bool) : Prop where
  base : ∀ a b, K.rest.Adj a b ↔ J.rest.Adj (e a) (e b)
  pins : ∀ i b, e (K.pin i b) = J.pin i (Flip (f i) b)
  compare : ∀ x y, tag x = tag y → P.Trace Q (f (tag x)) x y

variable (h : Fit K J P Q tag e f)

include h in
lemma Fit.symm : Fit J K Q P tag e.symm f := by
  refine ⟨fun a b => ?_,fun i b => ?_,fun x y g => ?_⟩
  · rw [h.base,e.apply_symm_apply,e.apply_symm_apply]
  · apply e.injective
    rw [e.apply_symm_apply,h.pins,Probe.flip_flip]
  obtain ⟨hx,hy,eq,hb⟩ := h.compare x y g
  refine ⟨hx.symm,hy.symm,eq.symm,?_⟩
  rw [hb]
  cases P.order x y <;> simp [Probe.flip_flip]

include h in
lemma Fit.depth (x : X) : P.depth x = Q.depth x := (h.compare x x rfl).1

include h in
lemma Fit.sibling {x y : X} {d : ℕ} (p : P.Sibling tag x y d) : Q.Sibling tag x y d := by
  obtain ⟨hg,hx,hy,hs,ho⟩ := p
  obtain ⟨ex,ey,es,eo⟩ := h.compare x y hg
  exact ⟨hg,by rwa [←ex],by rwa [←ey],es.symm.trans hs,by rw [eo,ho];rfl⟩

include h in
lemma Fit.members (x : X) (d : ℕ) : P.members tag x d = Q.members tag x d := by
  ext y
  constructor
  · rintro ⟨hy,h'|h'⟩
    · exact ⟨hy,Or.inl (by rw [←(h.compare x y hy).2.2.1]; exact h')⟩
    exact ⟨hy,Or.inr (h.sibling h')⟩
  rintro ⟨hy,h'|h'⟩
  · exact ⟨hy,Or.inl (by rw [(h.compare x y hy).2.2.1]; exact h')⟩
  exact ⟨hy,Or.inr (h.symm.sibling h')⟩

include h in
lemma Fit.along {x y : X} {d : ℕ} {b : Bool} (p : P.Along tag x y d b) :
    Q.Along tag x y d (Flip (f (tag x)) b) := by
  obtain ⟨hg,hx,hy,hs,ho⟩ := p
  obtain ⟨ex,ey,es,eo⟩ := h.compare x y hg
  exact ⟨hg,by rwa [←ex],by rwa [←ey],es.symm.trans hs,by rw [eo,ho];rfl⟩

include h in
lemma Fit.back {x y : X} {d : ℕ} {b : Bool} (p : Q.Along tag x y d (Flip (f (tag x)) b)) :
    P.Along tag x y d b := by
  simpa [Probe.flip_flip] using h.symm.along p

include h in
lemma Fit.consecutive {x y : X} {d : ℕ} {b : Bool} (p : P.Consecutive tag x y d b) :
    Q.Consecutive tag x y d (Flip (f (tag x)) b) := by
  refine ⟨h.along p.1,?_⟩
  rintro ⟨z,hz,kz⟩
  rw [hz.1] at kz
  exact p.2 ⟨z,h.back hz,h.back kz⟩

include h in
lemma Fit.outer {x : X} {d : ℕ} {b : Bool} (p : P.End tag x d b) :
    Q.End tag x d (Flip (f (tag x)) b) :=
  ⟨by rw [←h.depth]; exact p.1,by rintro ⟨y,hy⟩; exact p.2 ⟨y,h.back hy⟩⟩

def mapPoint (e : V ≃ W) (f : I → Bool) : Point V I X → Point W I X
  | .base a => .base (e a)
  | .mark x => .mark x
  | .pole i d u b => .pole i d u (Flip (f i) b)

lemma inverse (p : Point V I X) : mapPoint e.symm f (mapPoint e f p) = p := by
  cases p <;> simp [mapPoint,Probe.flip_flip]

include h in
lemma Fit.socket (x : X) (d : ℕ) (b : Bool) :
    mapPoint e f (P.socket tag x d b) = Q.socket tag x d (Flip (f (tag x)) b) := by
  unfold Poles.socket
  rw [h.depth,h.members]
  split <;> rfl

include h in
lemma Fit.valid {p : Point V I X} (v : P.Valid tag p) : Q.Valid tag (mapPoint e f p) := by
  rcases v with ⟨x,rfl⟩|⟨x,d,b,hd,rfl⟩
  · exact Or.inl ⟨_,rfl⟩
  exact Or.inr ⟨x,d,_,by rwa [← h.depth],h.socket _ _ _⟩

include h in
lemma Fit.arc {x y : Point V I X} (a : Arc K P tag x y) :
    Arc J Q tag (mapPoint e f x) (mapPoint e f y) := by
  cases a with
  | plain _ _ a => exact .plain _ _ ((h.base _ _).mp a)
  | outside x b p =>
    rw [h.socket,mapPoint,h.pins]
    exact .outside _ _ (h.outer p)
  | inside x d b p =>
    rw [h.socket,h.socket]
    exact .inside _ _ _ (h.outer p)
  | serial x y d b p =>
    rw [h.socket,h.socket,←p.1.1,Probe.flip_not]
    exact .serial _ _ _ _ (h.consecutive p)
  | empty x d b l n =>
    rw [h.socket,h.socket,Probe.flip_not]
    exact .empty _ _ _ (by rwa [←h.depth]) (by rintro ⟨y,hy⟩; exact n ⟨y,h.symm.sibling hy⟩)

include h in
def Fit.map (v : P.Vertex tag V) : Q.Vertex tag W := ⟨_,h.valid v.property⟩

include h in
def Fit.equiv : P.Vertex tag V ≃ Q.Vertex tag W where
  toFun := h.map
  invFun := h.symm.map
  left_inv _ := Subtype.ext (inverse _)
  right_inv _ := Subtype.ext (inverse (e := e.symm) _)

include h in
lemma Fit.edge {a b : P.Vertex tag V} (g : (expand K P tag).Adj a b) :
    (expand J Q tag).Adj (h.equiv a) (h.equiv b) :=
  ⟨fun k => g.1 (h.equiv.injective k),g.2.imp h.arc h.arc⟩

include h in
lemma Fit.maps (a b : P.Vertex tag V) :
    (expand K P tag).Adj a b ↔ (expand J Q tag).Adj (h.equiv a) (h.equiv b) := by
  refine ⟨h.edge,fun g => ?_⟩
  have hg : (expand K P tag).Adj (h.equiv.symm (h.equiv a)) (h.equiv.symm (h.equiv b)) :=
    h.symm.edge g
  simpa using hg

end Expand

end CuttableEncodingProof
