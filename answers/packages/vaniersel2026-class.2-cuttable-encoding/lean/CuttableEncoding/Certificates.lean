module

public import CuttableEncoding.Decode

set_option autoImplicit false

@[expose] public section

namespace CuttableEncodingProof

open CuttableEncoding

namespace Probe

open SimpleGraph Kernel
open scoped BigOperators

variable {V W I : Type}

variable {K : Kernel V I} {J : Kernel W I} {o : I → Prop}

def Match (K : Kernel V I) (J : Kernel W I) (i j : I) (s t : Bool) : Prop :=
  ∀ a b, K.rest.edist (K.pin i a) (K.pin j b) =
    J.rest.edist (J.pin i (Flip s a)) (J.pin j (Flip t b))

structure Samples (K : Kernel V I) (J : Kernel W I) (flex : I → Prop) (c : I → Bool) : Prop where
  pair : ∀ i j, ∃ s t, (¬flex i → s = c i) ∧ (¬flex j → t = c j) ∧ Match K J i j s t
  triple : ∀ i j k, flex i → flex j → ∃ s t u, (¬flex k → u = c k) ∧
    Match K J i j s t ∧ Match K J i k s u ∧ Match K J j k t u

variable [Fintype V] [Fintype W] [Fintype I]

def Stamp (K : Kernel V I) (J : Kernel W I) (o : I → Prop) (i j : I) (c : Bool) :=
  ∀ (e : V ⊕ I ≃ W ⊕ I) (f : I → Bool), (∀ x y, K.whole.Adj x y ↔ J.whole.Adj (e x) (e y)) →
    K.Place J e f i → K.Place J e f j → (i = j → o i → f i = false) → f i = c

structure Cert (K : Kernel V I) (J : Kernel W I) (o : I → Prop) (i j : I) (c : Bool) : Prop where
  hand : o i → c = false
  rows : ∀ b, Row K J (K.pin i b) (J.pin i (Flip c b))
  stamp : ¬ Flexible K o i → Stamp K J o i j c

omit [Fintype I] [Fintype V] [Fintype W] in
lemma flip_flip (s b : Bool) : Flip s (Flip s b) = b := by cases s <;> cases b <;> rfl

omit [Fintype I] [Fintype V] [Fintype W] in
lemma negate_flip {s t : Bool} (ne : s ≠ t) (b : Bool) : Flip t (!b) = Flip s b := by
  cases s <;> cases t <;> cases b <;> simp [Flip] at *

lemma flex_both {i : I} (h : Flexible K o i) (a b : Bool) :
    Row K K (K.pin i a) (K.pin i b) := by
  cases a <;> cases b
  · exact fun _ _ => rfl
  · exact h.2
  · exact fun j n => (h.2 j n).symm
  exact fun _ _ => rfl

lemma certified {i j : I} {c : Bool} (d : K.Reads J o) (h : Stamp K J o i j c)
    (hc : o i → c = false) : Cert K J o i j c := by
  refine ⟨hc,fun b a n => ?_,fun _ => h⟩
  obtain ⟨e,f,g,hi,hj,ha,_,ho,_⟩ := d i j a a
  rw [← h e f g hi hj ho]
  exact match_row g hi ha b n

lemma certify (d : K.Reads J o) (i : I) : ∃ j c, Cert K J o i j c := by
  by_cases ho : o i
  · exact ⟨i,false,certified d (fun _ _ _ _ _ h => h rfl ho) (fun _ => rfl)⟩
  by_cases hf : Flexible K o i
  · refine ⟨i,false,fun h => (ho h).elim,?_,fun hn => (hn hf).elim⟩
    intro b a n
    obtain ⟨e,f,g,hi,ha,_⟩ := d i a i a
    have h := match_row g hi ha (Flip (f i) (Flip false b)) n
    rw [flip_flip] at h
    exact (flex_both hf _ _ a n).trans h
  have notrow : ¬Row K K (K.pin i false) (K.pin i true) := fun e => hf ⟨ho,e⟩
  unfold Row Raw at notrow
  push Not at notrow
  obtain ⟨j,n,h⟩ := notrow
  obtain ⟨e,f,g,hi,hj,_⟩ := d i j i j
  refine ⟨j,f i,certified d ?_ (fun h => (ho h).elim)⟩
  intro u t k ui uj _
  by_contra ne
  apply h
  have hz := match_row k ui uj false n
  have h1 := match_row g hi hj (!false) n
  rw [negate_flip ne false] at h1
  exact hz.trans h1.symm

lemma Cert.any {i j : I} {c : Bool} (h : Cert K J o i j c) (s : Bool)
    (hs : ¬Flexible K o i → s = c) (a : Bool) : Row K J (K.pin i a) (J.pin i (Flip s a)) := by
  by_cases e : s = c
  · rw [e]
    exact h.rows _
  have f : Flexible K o i := by_contradiction (fun hn => e (hs hn))
  intro k n
  rw [flex_both f a (!a) k n,h.rows (!a) k n,negate_flip e]

lemma Cert.flex_right {i j : I} {c : Bool} (h : Cert K J o i j c) (f : Flexible K o i) :
    Flexible J o i := by
  refine ⟨f.1,fun k n => ?_⟩
  have r (b : Bool) := h.rows (Flip c b) k n
  simp only [flip_flip] at r
  rw [← r,← r]
  exact flex_both f _ _ k n

lemma local_card (d : K.Reads J o) {l : I → I} {w : I → Bool}
    (h : ∀ i, Cert K J o i (l i) (w i)) {e : V ⊕ I ≃ W ⊕ I} {f : I → Bool}
    {i j : I} (iso : ∀ x y, K.whole.Adj x y ↔ J.whole.Adj (e x) (e y))
    (hi : K.Place J e f i) (hj : K.Place J e f j)
    (si : ¬ Flexible K o i → f i = w i) (sj : ¬ Flexible K o j → f j = w j) :
    Match K J i j (f i) (f j) := by
  intro a b
  exact count_dist (same_killed (basis d) ((h i).any _ si _) ((h j).any _ sj _)
    (match_pair iso hi hj a b))

lemma samples (d : K.Reads J o) {l : I → I} {w : I → Bool}
    (h : ∀ i, Cert K J o i (l i) (w i)) : Samples K J (Flexible K o) w := by
  constructor
  · intro i j
    obtain ⟨e,f,g,hi,ha,hj,hb,si,sj⟩ := d i (l i) j (l j)
    have a := fun n => (h i).stamp n e f g hi ha si
    have b := fun n => (h j).stamp n e f g hj hb sj
    exact ⟨_,_,a,b,local_card d h g hi hj a b⟩
  intro i j k fi fj
  obtain ⟨e,f,g,hi,hj,hk,ha,_,sk⟩ := d i j k (l k)
  have a : ¬Flexible K o i → f i = w i := fun n => (n fi).elim
  have b : ¬Flexible K o j → f j = w j := fun n => (n fj).elim
  have c := fun n => (h k).stamp n e f g hk ha sk
  exact ⟨_,_,_,c,local_card d h g hi hj a b,local_card d h g hi hk a c,local_card d h g hj hk b c⟩

end Probe

end CuttableEncodingProof
