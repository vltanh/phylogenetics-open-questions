module

public import FixedTierMixing.Rooted

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing.Proof

open Finset
open scoped Classical

inductive Pattern : ArcBag → ArcBag → Prop
  | empty (A : ArcBag) (p c q d t a : ℕ) :
      Pattern (A + arc p t + arc t c + arc q d + arc t a)
        (A + arc p c + arc q t + arc t d + arc t a)
  | tube (A : ArcBag) (p c q d t a u v : ℕ) (link : Directed A u v) :
      Pattern (bottom (A + arc q d) p t c u v a)
        (bottom (A + arc p c) q t d u v a)

variable {A B : ArcBag} {p q t c d a u v : ℕ}

lemma redirected (path : Directed A u v) (i s : ℕ) :
    Directed (redirect A i s + arc s i) (bump i s u) v := by
  have attach (x) : Directed (redirect A i s + arc s i) (bump i s x) x := by
    by_cases e : x = i
    · subst x
      rw [bump,ite_eq_left rfl]
      exact .next (.refl _) (by simp [arc])
    · rw [bump,ite_eq_right e]
      exact .refl _
  induction path with
  | refl => exact attach _
  | @next x y _ last ih =>
    have e : (x,bump i s y) ∈ redirect A i s + arc s i :=
      Multiset.mem_add.mpr (.inl (Multiset.mem_map.mpr ⟨_,last,rfl⟩))
    have pre := Directed.next ih e
    by_cases h : y = i
    · subst y
      rw [show bump i s i = s by simp [bump]] at pre
      exact .next pre (by simp [arc])
    rw [show bump i s y = y by simp [bump,h]] at pre
    exact pre

lemma redirect_empty (A : ArcBag) (p c q d t a i s l : ℕ) :
    Pattern (grow (A + arc p t + arc t c + arc q d + arc t a) i s l)
      (grow (A + arc p c + arc q t + arc t d + arc t a) i s l) := by
  by_cases h : t = i
  · subst i
    have w := Pattern.tube (redirect A t s + arc s l)
      p (bump t s c) q (bump t s d) t (bump t s a) s s (.refl _)
    convert w using 1 <;>
      simp only [grow,redirect,arc,bottom,Multiset.map_add,Multiset.map_singleton,
        show bump t s t = s by simp [bump]] <;> simp only [add_comm,add_left_comm]
  have w := Pattern.empty (redirect A i s + arc s i + arc s l)
    p (bump i s c) q (bump i s d) t (bump i s a)
  convert w using 1 <;>
    simp only [grow,redirect,arc,Multiset.map_add,Multiset.map_singleton,
      show bump i s t = t by simp [bump,h]] <;> simp only [add_comm,add_left_comm]

lemma redirect_tube (link : Directed A u v) (p c q d t a i s l : ℕ) :
    Pattern (grow (bottom (A + arc q d) p t c u v a) i s l)
      (grow (bottom (A + arc p c) q t d u v a) i s l) := by
  by_cases h : t = i
  · subst i
    have path : Directed (redirect A t s + arc v s + arc s l) (bump t s u) s := by
      have path' : ∀ {x y}, Directed A x y →
          Directed (redirect A t s + arc v s + arc s l) (bump t s x) y ∨
          Directed (redirect A t s + arc v s + arc s l) (bump t s x) s := by
        intro x y dxy
        induction dxy with
        | refl =>
          by_cases e : x = t
          · right; rw [bump,ite_eq_left e]; exact .refl _
          · left; rw [bump,ite_eq_right e]; exact .refl _
        | @next y z _ last ih =>
          rcases ih with pre|done
          · have e : (y,bump t s z) ∈ redirect A t s + arc v s + arc s l :=
              Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl
                (Multiset.mem_map.mpr ⟨_,last,rfl⟩))))
            have ext := Directed.next pre e
            by_cases h : z = t
            · right
              simpa [bump,h] using ext
            left
            simpa [bump,h] using ext
          exact .inr done
      rcases path' link with pre|done
      · exact .next pre (by simp [arc])
      exact done
    have w := Pattern.tube _ p (bump t s c) q (bump t s d) t (bump t s a)
      (bump t s u) s path
    convert w using 1 <;>
      simp only [grow,redirect,arc,bottom,Multiset.map_add,Multiset.map_singleton,
        show bump t s t = s by simp [bump]] <;> simp only [add_comm,add_left_comm]
  have path : Directed (redirect A i s + arc s i + arc s l) (bump i s u) v :=
    directed_mono (redirected link i s) (fun _ hz => Multiset.mem_add.mpr (Or.inl hz))
  have w := Pattern.tube _ p (bump i s c) q (bump i s d) t (bump i s a)
    (bump i s u) v path
  convert w using 1 <;>
    simp only [grow,redirect,arc,bottom,Multiset.map_add,Multiset.map_singleton,
      show bump i s t = t by simp [bump,h]] <;> simp only [add_comm,add_left_comm]

lemma tube_structure (w : CoordinateChange A B) : Pattern A B := by
  induction w with
  | split => exact .empty ..
  | later _ i s l ih =>
    cases ih with
    | empty => exact redirect_empty ..
    | tube _ _ _ _ _ _ _ _ _ path => exact redirect_tube path ..

end FixedTierMixing.Proof
