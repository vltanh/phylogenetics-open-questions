module

public import CuttableEncoding.FirstHit

set_option autoImplicit false

@[expose] public section

namespace CuttableEncodingProof

open CuttableEncoding

namespace Probe

open SimpleGraph Kernel
open scoped BigOperators

variable {V W I : Type}

variable {K : Kernel V I} {J : Kernel W I} {x y : V} {u v : W}
  [Fintype V] [Fintype W] [Fintype I]

def Raw (K : Kernel V I) (J : Kernel W I) (x : V ⊕ I) (u : W ⊕ I)
    (y : V ⊕ I) (v : W ⊕ I) : Prop :=
  ∀ n, count K.whole x y n = count J.whole u v n

def Basis (K : Kernel V I) (J : Kernel W I) : Prop :=
  ∀ i j, Raw K J (.inr i) (.inr i) (.inr j) (.inr j)

def Row (K : Kernel V I) (J : Kernel W I) (x : V) (u : W) : Prop :=
  ∀ j, Raw K J (.inl x) (.inl u) (.inr j) (.inr j)

lemma same_hit (m : Basis K J) (rx : Row K J x u) (i : I) (n : ℕ) :
    arrival K x i n = arrival J u i n := by
  induction n using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    have e := rx i (n+1)
    rw [at_mark,at_mark] at e
    have eq : (∑ t ∈ Finset.range n, ∑ j, arrival K x j t *
        count K.whole (.inr j) (.inr i) (n-t)) =
      (∑ t ∈ Finset.range n, ∑ j, arrival J u j t *
        count J.whole (.inr j) (.inr i) (n-t)) := by
      refine Finset.sum_congr rfl (fun t ht => Finset.sum_congr rfl (fun j _ => ?_))
      rw [ih t (Finset.mem_range.mp ht) j,m j i]
    rw [eq] at e
    exact Nat.add_left_cancel e

lemma same_killed (m : Basis K J) (rx : Row K J x u) (ry : Row K J y v)
    (p : Raw K J (.inl x) (.inl u) (.inl y) (.inl v)) (n : ℕ) :
    count K.rest x y n = count J.rest u v n := by
  have h := p n
  rw [decompose,decompose] at h
  have eq : cost K x (.inl y) n = cost J u (.inl v) n := by
    unfold cost
    refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [same_hit m rx,count_sym K.whole,ry j,count_sym J.whole]
  rw [eq] at h
  exact Nat.add_right_cancel h

def Flexible (K : Kernel V I) (ordered : I → Prop) (i : I) :=
  ¬ordered i ∧ Row K K (K.pin i false) (K.pin i true)

lemma flex_hit {ordered : I → Prop} {i : I} (hK : K.Regular) (f : Flexible K ordered i)
    (j : I) (n : ℕ) :
    count K.rest (K.pin i false) (K.pin j false) n +
      count K.rest (K.pin i false) (K.pin j true) n =
    count K.rest (K.pin i true) (K.pin j false) n +
      count K.rest (K.pin i true) (K.pin j true) n := by
  rw [← hit_sum K _ hK,← hit_sum K _ hK]
  exact same_hit (fun _ _ _ => rfl) f.2 j n

lemma match_mark {e : V ⊕ I ≃ W ⊕ I} {f : I → Bool} {i j : I}
    (iso : ∀ x y, K.whole.Adj x y ↔ J.whole.Adj (e x) (e y))
    (hi : K.Place J e f i) (hj : K.Place J e f j) :
    Raw K J (.inr i) (.inr i) (.inr j) (.inr j) := by
  intro n
  rw [count_equiv e iso,hi.1,hj.1]

lemma match_row {e : V ⊕ I ≃ W ⊕ I} {f : I → Bool} {i j : I}
    (iso : ∀ x y, K.whole.Adj x y ↔ J.whole.Adj (e x) (e y))
    (hi : K.Place J e f i) (hj : K.Place J e f j) (b : Bool) :
    Raw K J (.inl (K.pin i b)) (.inl (J.pin i (Flip (f i) b))) (.inr j) (.inr j) := by
  intro n
  rw [count_equiv e iso,hi.2,hj.1]

lemma match_pair {e : V ⊕ I ≃ W ⊕ I} {f : I → Bool} {i j : I}
    (iso : ∀ x y, K.whole.Adj x y ↔ J.whole.Adj (e x) (e y))
    (hi : K.Place J e f i) (hj : K.Place J e f j) (a b : Bool) :
    Raw K J (.inl (K.pin i a)) (.inl (J.pin i (Flip (f i) a)))
      (.inl (K.pin j b)) (.inl (J.pin j (Flip (f j) b))) := by
  intro n
  rw [count_equiv e iso,hi.2,hj.2]

lemma basis {ordered : I → Prop} (d : K.Reads J ordered) : Basis K J := by
  intro i j
  obtain ⟨_,_,iso,a,b,_⟩ := d i j i j
  exact match_mark iso a b

end Probe

end CuttableEncodingProof
