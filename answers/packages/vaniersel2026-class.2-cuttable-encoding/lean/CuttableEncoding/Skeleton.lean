module

public import CuttableEncoding.FrameDefs

set_option autoImplicit false

@[expose] public section

namespace CuttableEncodingProof

open CuttableEncoding

namespace Splits

variable {X : Type} {P Q : Branch X} {a b c d : X} {S T : Skeleton X}

lemma swap (p : Equivalence P) (h : Separate P a b c) : Separate P b a c :=
  ⟨fun e => h.1 (p.symm e),h.2.2,h.2.1⟩

lemma turn (p : Equivalence P) (h : Separate P a b c) : Separate P b c a :=
  ⟨h.2.2,fun e => h.1 (p.symm e),fun e => h.2.1 (p.symm e)⟩

lemma across (p : Equivalence P) (n : ¬ P a b) (e : P a c) : ¬P b c :=
  fun h => n (p.trans e (p.symm h))

lemma spread (p : Equivalence P) (q : Equivalence Q)
    (h : Separate P a b c) (g : Separate Q a b c) (x : X) :
    ∃ i j k, Separate P i j k ∧ Separate Q i j k ∧ Separate P i j x := by
  by_cases f : P a x
  · exact ⟨b,c,a,turn p h,turn q g,h.2.2,across p h.1 f,across p h.2.1 f⟩
  by_cases e : P b x
  · exact ⟨c,a,b,turn p (turn p h),turn q (turn q g),
      (turn p (turn p h)).1,across p h.2.2 e,f⟩
  exact ⟨a,b,c,h,g,h.1,f,e⟩

lemma shift (valid : T.Valid) (views : ∀ i j k l, S.Together i j k l → T.Together i j k l)
    (hp : P ∈ S.centers) (hq : Q ∈ T.centers)
    (h : Separate P a b c) (g : Separate Q a b c) (k : Separate P a b d) :
    Separate Q a b d := by
  obtain ⟨R,hr,hs,h'⟩ := views _ _ _ _ ⟨P,hp,h,k⟩
  rwa [valid.2.1 _ _ _ R hr Q hq hs g] at h'

lemma directions (s : S.Valid) (t : T.Valid)
    (views : ∀ i j k l, S.Together i j k l → T.Together i j k l)
    (hp : P ∈ S.centers) (hq : Q ∈ T.centers)
    (h : Separate P a b c) (g : Separate Q a b c) (x y : X) (n : ¬P x y) : ¬Q x y := by
  have p := (s.1 _ hp).1
  have q := (t.1 _ hq).1
  obtain ⟨i,j,k,hi,hj,hx⟩ := spread p q h g x
  have gx := shift t views hp hq hi hj hx
  have step := fun {u v : X} (m : Separate P u v x) (r : Separate Q u v x) (n' : ¬P v y) =>
    shift t views hp hq (turn p m) (turn q r) (show Separate P v x y from ⟨m.2.2,n',n⟩)
  by_cases hjy : P j y
  · have n' : ¬P i y := fun e => hx.1 (p.trans e (p.symm hjy))
    exact (step (swap p hx) (swap q gx) n').2.2
  exact (step hx gx hjy).2.2

lemma subset (s : S.Valid) (t : T.Valid)
    (views : ∀ i j k l, S.Together i j k l ↔ T.Together i j k l) : S.centers ⊆ T.centers := by
  intro P hp
  obtain ⟨_,a,b,c,h⟩ := s.1 _ hp
  obtain ⟨Q,hq,g,_⟩ := (views a b c c).mp ⟨P,hp,h,h⟩
  have e : P = Q := by
    funext x y
    exact propext (not_iff_not.mp ⟨directions s t (fun i j k l => (views i j k l).mp)
      hp hq h g x y,directions t s (fun i j k l => (views i j k l).mpr) hq hp g h x y⟩)
  rwa [e]

lemma off (s : S.Valid) (hp : P ∈ S.centers) (x : X) : ∃ a b, Separate P x a b := by
  obtain ⟨p,a,b,c,h⟩ := s.1 _ hp
  obtain ⟨i,j,_,_,_,k⟩ := spread p p h h x
  exact ⟨i,j,turn p (turn p k)⟩

lemma see_link (s : S.Valid) (hp : P ∈ S.centers) (hq : Q ∈ S.centers)
    (e : Neighbor P Q) : ∃ a b c d, Separate P a b c ∧ Separate Q c d a := by
  obtain ⟨x,y,m⟩ := e
  obtain ⟨a,b,ha⟩ := off s hp x
  obtain ⟨c,d,hc⟩ := off s hq y
  have p := (s.1 _ hp).1
  have q := (s.1 _ hq).1
  have xc := (m c).mpr hc.1
  have ya : Q y a := by_contradiction (fun n => ha.1 ((m a).mpr n))
  exact ⟨a,b,c,d,⟨ha.2.2,across p ha.1 xc,across p ha.2.1 xc⟩,
    ⟨hc.2.2,across q hc.1 ya,across q hc.2.1 ya⟩⟩

end Splits

open Splits in
theorem skeleton_encoding {X : Type} (S T : Skeleton X) (s : S.Valid) (t : T.Valid)
    (h : S.Cards T) : S = T := by
  have centers := Set.Subset.antisymm (subset s t h.1)
    (subset t s (fun _ _ _ _ => (h.1 _ _ _ _).symm))
  have link : S.link = T.link := by
    funext P Q
    by_cases n : P ∈ S.centers ∧ Q ∈ S.centers ∧ Neighbor P Q
    · obtain ⟨p,q,n⟩ := n
      obtain ⟨a,b,c,d,m,r⟩ := see_link s p q n
      exact h.2.2 a b c d P P Q Q ⟨p,m⟩ ⟨centers ▸ p,m⟩ ⟨q,r⟩ ⟨centers ▸ q,r⟩ n n
    have f := mt (s.2.2.1 P Q) n
    rw [centers] at n
    have g := mt (t.2.2.1 P Q) n
    exact (not_not.mp f).trans (not_not.mp g).symm
  have arm : S.arm = T.arm := by
    funext P a
    by_cases n : P ∈ S.centers ∧ Pendant P a
    · obtain ⟨p,n⟩ := n
      obtain ⟨b,c,r⟩ := off s p a
      exact h.2.1 a b c P P ⟨p,r⟩ ⟨centers ▸ p,r⟩ n n
    have f := mt (s.2.2.2 P a) n
    rw [centers] at n
    have g := mt (t.2.2.2 P a) n
    exact (not_not.mp f).trans (not_not.mp g).symm
  cases S
  cases T
  simp_all

end CuttableEncodingProof
