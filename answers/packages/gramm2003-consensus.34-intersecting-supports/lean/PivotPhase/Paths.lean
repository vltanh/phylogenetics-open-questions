module
public import PivotPhase.Compression
import Mathlib.Tactic
@[expose] public noncomputable section
namespace PivotPhase
open Finset
open scoped Classical

variable {X R : Type*}

theorem chain (x y z c : X → Bool)
    (xy : ∀ i j, x i ≠ y i → x j ≠ y j → (c i ^^ x i) = (c j ^^ x j))
    (xz : ∀ i j, x i ≠ z i → x j ≠ z j → (c i ^^ x i) = (c j ^^ x j))
    (yz : ∀ i j, y i ≠ z i → y j ≠ z j → (c i ^^ y i) = (c j ^^ y j))
    (i j k : X) (a : x i ≠ y i) (b : x j ≠ y j) (d : y i = z i)
    (e : x j = z j) (h : x k = y k) (ne : x k ≠ z k) : False := by
  have u := xy i j a b
  have v := xz i k (by rwa [← d]) ne
  have w := yz j k (by rw [← e]; exact b.symm) (by rwa [← h])
  rw [← h,← v,u] at w
  exact b (by simpa using w.symm)

theorem span [Fintype X] (x y z : X → Bool)
    (mx : #{i | y i ≠ z i} ≤ #{i | x i ≠ y i})
    (my : #{i | x i ≠ z i} ≤ #{i | x i ≠ y i})
    (c : X → Bool)
    (xy : ∀ i j, x i ≠ y i → x j ≠ y j → (c i ^^ x i) = (c j ^^ x j))
    (xz : ∀ i j, x i ≠ z i → x j ≠ z j → (c i ^^ x i) = (c j ^^ x j))
    (yz : ∀ i j, y i ≠ z i → y j ≠ z j → (c i ^^ y i) = (c j ^^ y j))
    (k : X) (h : x k = y k) : x k = z k := by
  by_contra ne
  have endpt (f : X → Bool) (n : f k ≠ z k)
      (m : #{i | f i ≠ z i} ≤ #{i | x i ≠ y i}) :
      ∃ i, x i ≠ y i ∧ f i = z i := by
    by_contra! a
    have u : ({i | x i ≠ y i} : Finset X) ⊂ ({i | f i ≠ z i} : Finset X) := by
      refine (ssubset_iff_of_subset ?_).mpr ⟨k,by simp [n],by simp [h]⟩
      exact fun i hi => mem_filter.mpr ⟨mem_univ _,a i (mem_filter.mp hi).2⟩
    exact (Nat.not_lt.mpr m) (card_lt_card u)
  obtain ⟨i,a,d⟩ := endpt y (by rwa [← h]) mx
  obtain ⟨j,b,e⟩ := endpt x ne my
  exact chain x y z c xy xz yz i j k a b d e h ne

theorem anchor (B : R → X → Bool) (x y : R)
    (bounds : ∀ k, B x k = B y k → ∀ r, B x k = B r k)
    (d : X → Bool)
    (xy : ∀ i j, B x i ≠ B y i → B x j ≠ B y j → (d i ^^ B x i) = (d j ^^ B x j))
    (u v : R) (i j : X) (a : B u i ≠ B v i) (b : B u j ≠ B v j)
    (covers : ∃ p q, (∀ r, B r i ≠ p ∨ B r j ≠ q)) :
    (d i ^^ B u i) = (d j ^^ B u j) := by
  have ni : B x i ≠ B y i := fun e => a ((bounds i e u).symm.trans (bounds i e v))
  have nj : B x j ≠ B y j := fun e => b ((bounds j e u).symm.trans (bounds j e v))
  have m := xy i j ni nj
  obtain ⟨p,q,h⟩ := covers
  have r := h x
  have s := h y
  have t := h u
  have w := h v
  have other (u v p : Bool) (h : u ≠ v) : u = p ∨ v = p := by
    clear * - h
    cases u <;> cases v <;> cases p <;> simp_all
  have u1 := other _ _ p ni
  have v1 := other _ _ q nj
  have u2 := other _ _ p a
  have v2 := other _ _ q b
  have u3 := other _ _ (B u i) ni
  have v3 := other _ _ (B u j) nj
  have e (a b p : Bool) (na : a ≠ p) (nb : b ≠ p) : a = b := by
    clear * - na nb
    cases a <;> cases b <;> cases p <;> simp_all
  have u4 := e (B x i) (B u i) p
  have v4 := e (B x j) (B u j) q
  have eq : (B x i = B u i ∧ B x j = B u j) ∨ (B x i ≠ B u i ∧ B x j ≠ B u j) := by
    grind
  rcases eq with ⟨l,k⟩|⟨l,k⟩
  · rwa [← l,← k]
  · have flip (s t : Bool) (st : s ≠ t) : t = !s := by
      clear * - st
      cases s <;> cases t <;> simp_all
    rw [flip _ _ l,flip _ _ k]
    simpa using congrArg Bool.not m

theorem phase (p q : Bool) (xs ys : R → Bool) :
    (∃ a b, ¬diagonal p q a b ∧ ∀ r, xs r ≠ a ∨ ys r ≠ b) ↔
    ∀ r s, xs r ≠ xs s → ys r ≠ ys s → (p ^^ xs r) = (q ^^ ys r) := by
  constructor
  · rintro ⟨a,b,h,w⟩ r s l m
    have one := w r
    have two := w s
    have f (u v : Bool) (e : u ≠ v) : v = !u := by
      clear * - e
      cases u <;> cases v <;> simp_all
    rw [f _ _ l, f _ _ m] at two
    suffices z : ∀ i j x y c d : Bool, ¬diagonal i j c d →
        (x ≠ c ∨ y ≠ d) → ((!x) ≠ c ∨ (!y) ≠ d) → (i ^^ x) = (j ^^ y) from
      z p q (xs r) (ys r) a b h one two
    unfold diagonal
    decide
  · intro h
    by_contra! all
    have a := all p (!q) (by cases p <;> cases q <;> simp [diagonal])
    have b := all (!p) q (by cases p <;> cases q <;> simp [diagonal])
    obtain ⟨r,u,v⟩ := a
    obtain ⟨s,w,z⟩ := b
    have bad := h r s (by simp [u,w]) (by simp [v,z])
    simp [u,v] at bad

end PivotPhase
