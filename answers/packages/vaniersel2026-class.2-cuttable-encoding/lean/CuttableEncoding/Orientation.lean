module

public import CuttableEncoding.Certificates
public import CuttableEncoding.FourPoint

set_option autoImplicit false

@[expose] public section

namespace CuttableEncodingProof

open CuttableEncoding

namespace Probe

open SimpleGraph Kernel
open scoped BigOperators

variable {V W I : Type}

variable {K : Kernel V I} {J : Kernel W I} {i j k : I} {a b c d : Bool}

def Near (K : Kernel V I) (i : I) (a : Bool) (j : I) (b : Bool) :=
  K.rest.edist (K.pin i a) (K.pin j b) < K.rest.edist (K.pin i (!a)) (K.pin j b)

def Active (K : Kernel V I) (i j : I) := ∃ a b, Near K i a j b

def Mirror (K : Kernel V I) (i j : I) :=
  ∀ a b, K.rest.edist (K.pin i a) (K.pin j b) = K.rest.edist (K.pin i (!a)) (K.pin j (!b))

lemma Mirror.symm (m : Mirror K i j) : Mirror K j i := by
  intro a b
  rw [edist_comm,m,edist_comm]

lemma Active.self (reg : K.Regular) (i : I) : Active K i i := by
  refine ⟨false,false,?_⟩
  unfold Near
  rw [edist_self]
  exact edist_pos_of_ne (reg.1 i).symm

lemma Near.neg (m : Mirror K i j) (h : Near K i a j b) : Near K i (!a) j (!b) := by
  unfold Near
  rw [← m a b,← m (!a) b]
  exact h

lemma Near.other (m : Mirror K i j) (h : Near K i a j b) : Near K j b i a := by
  unfold Near
  rw [edist_comm,edist_comm (u := K.pin j (!b))]
  have e := m (!a) b
  rw [Bool.not_not] at e
  rw [←e]
  exact h

lemma Active.symm (m : Mirror K i j) (h : Active K i j) : Active K j i := by
  obtain ⟨_,_,e⟩ := h
  exact ⟨_,_,e.other m⟩

lemma inactive {i j : I} (h : ¬Active K i j) (a b c : Bool) :
    K.rest.edist (K.pin i a) (K.pin j c) = K.rest.edist (K.pin i b) (K.pin j c) := by
  by_cases e : a = b
  · rw [e]
  have f : b = !a := by cases a <;> cases b <;> simp_all
  subst b
  exact le_antisymm (le_of_not_gt (fun h' => h ⟨!a,c,by simpa [Near] using h'⟩))
    (le_of_not_gt (fun h' => h ⟨a,c,h'⟩))

lemma opposite (x y : Bool) : Flip (!x) (!y) = Flip x y := by cases x <;> cases y <;> rfl

lemma flip_not (x y : Bool) : Flip x (!y) = !(Flip x y) := by cases x <;> cases y <;> rfl

lemma flip_neg (x y : Bool) : Flip (!x) y = !(Flip x y) := by cases x <;> cases y <;> rfl

lemma other {x y : Bool} (ne : x ≠ y) : y = !x := by cases x <;> cases y <;> simp_all

lemma Match.symm (h : Match K J i j a b) : Match K J j i b a := by
  intro x y
  rw [edist_comm,h,edist_comm]

lemma Match.left (h : Match K J i j a b) (nm : ¬Active K i j) (c : Bool) :
    Match K J i j c b := by
  by_cases e : a = c
  · rwa [←e]
  rw [other e]
  intro x y
  rw [inactive nm x (!x) y,h,flip_neg,flip_not]

lemma Match.swap (h : Match K J i j a b) (m : Mirror K i j) :
    Match K J i j (!a) (!b) := by
  intro x y
  rw [m,h,flip_neg,flip_neg,flip_not,flip_not]

lemma Match.unique (h : Match K J i j a b) (g : Match K J i j c b)
    (hi : Active K i j) : a = c := by
  by_contra ne
  obtain ⟨x,y,e⟩ := hi
  unfold Near at e
  rw [h,g (!x),negate_flip ne] at e
  exact lt_irrefl _ e

lemma Match.prefer (h : Match K J i j a b) {u v : Bool} (n : Near K i u j v) :
    Near J i (Flip a u) j (Flip b v) := by
  unfold Near at *
  rw [h,h,flip_not] at n
  exact n

lemma Match.reverse (h : Match K J i j a b) : Match J K i j a b := by
  intro x y
  rw [h,flip_flip,flip_flip]

lemma Match.diagonal (h : Match K J i i a b) (r : J.Regular) (x : Bool) :
    K.rest.edist (K.pin i x) (K.pin i (!x)) =
    J.rest.edist (J.pin i false) (J.pin i true) := by
  have e := h false false
  rw [edist_self,eq_comm,edist_eq_zero_iff] at e
  cases x <;> cases a <;> cases b <;> simp [Flip] at * <;>
    first | exact (r.1 i e).elim | exact (r.1 i e.symm).elim |
      simpa [Flip,edist_comm] using h false true

lemma Match.gap (h : Match K J i i a b) (r : J.Regular) (x y : Bool) :
    K.rest.edist (K.pin i x) (K.pin i (!x)) =
    J.rest.edist (J.pin i y) (J.pin i (!y)) := by
  rw [h.diagonal r x]
  cases y
  · rfl
  exact edist_comm

lemma mirror_edges [Fintype V] [Fintype I] {o : I → Prop} (reg : K.Regular)
    (fi : Flexible K o i) (fj : Flexible K o j) : Mirror K i j := by
  intro a b
  apply count_dist
  intro n
  have hi := flex_hit reg fi j n
  have hj := flex_hit reg fj i n
  rw [count_sym K.rest (K.pin j false) (K.pin i false),
      count_sym K.rest (K.pin j false) (K.pin i true),
      count_sym K.rest (K.pin j true) (K.pin i false),
      count_sym K.rest (K.pin j true) (K.pin i true)] at hj
  cases a <;> cases b <;> simp only [Bool.not_false,Bool.not_true] <;> omega

lemma propagate [Fintype V] (reg : K.Regular) (m : Mirror K i j) (h : Near K i a j b)
    (n : Near K i a k c) : Near K j b k c := by
  apply follows reg.2.1 (m a b) _ h n
  simpa using m (!a) b

lemma support_le [Fintype V] (reg : K.Regular) (m : Mirror K i j)
    (h : Active K i j) (k : I) (hk : Active K i k) : Active K j k := by
  obtain ⟨a,b,near⟩ := h
  obtain ⟨t,c,g⟩ := hk
  by_cases ht : a = t
  · subst t
    exact ⟨_,_,propagate reg m near g⟩
  rw [other ht] at g
  exact ⟨_,_,propagate reg m (near.neg m) g⟩

lemma support_eq [Fintype V] (reg : K.Regular) (m : Mirror K i j)
    (h : Active K i j) : Active K i = Active K j :=
  funext (fun k => propext ⟨support_le reg m h k,support_le reg m.symm (h.symm m) k⟩)

end Probe

end CuttableEncodingProof
