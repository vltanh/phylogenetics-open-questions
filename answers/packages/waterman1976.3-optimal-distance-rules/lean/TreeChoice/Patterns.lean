module
public import TreeChoice.Quartet
import Mathlib.Tactic
@[expose] public noncomputable section
namespace TreeChoice
open Finset
open scoped Classical

theorem conditional (a b c d t : ℝ) :
    ((1+t)*(1+a)*(1+b)*(1+c)*(1+d)+(1-t)*(1+a)*(1+b)*(1-c)*(1-d)+
      (1-t)*(1-a)*(1-b)*(1+c)*(1+d)+(1+t)*(1-a)*(1-b)*(1-c)*(1-d))/64 =
      cherry a b c d t / 16 := by
  unfold cherry
  ring

theorem trade (k : ℕ) : sites (evens k) = k+4 ∧ sites (odds k) = k+4 ∧
    hamming (evens k) = hamming (odds k) := by
  simp [hamming,evens,odds,sites]
  omega

set_option maxHeartbeats 500000 in
theorem short_fiber (p q : Profile) (he : hamming p = hamming q)
    (hs : sites p = sites q) (small : sites p ≤ 4) :
    p = q ∨ p = evens 0 ∧ q = odds 0 ∨ p = odds 0 ∧ q = evens 0 := by
  simp only [hamming,Prod.mk.injEq] at he
  unfold sites at hs small
  obtain ⟨e,f,g,h,i,j⟩ := he
  have e1 : p.ab + q.zero = q.ab + p.zero := by linarith
  have e2 : p.ac + q.zero = q.ac + p.zero := by linarith
  have e3 : p.ad + q.zero = q.ad + p.zero := by linarith
  have e4 : p.a + p.zero = q.a + q.zero := by linarith
  have e5 : p.b + p.zero = q.b + q.zero := by linarith
  have e6 : p.c + p.zero = q.c + q.zero := by linarith
  have e7 : p.d + p.zero = q.d + q.zero := by linarith
  clear e f g h i j
  rcases lt_trichotomy p.zero q.zero with lt|eq|gt
  · have a : 1 ≤ p.a ∧ 1 ≤ p.b ∧ 1 ≤ p.c ∧ 1 ≤ p.d := by omega
    have smallP : p.zero = 0 ∧ p.ab = 0 ∧ p.ac = 0 ∧ p.ad = 0 ∧
        p.a = 1 ∧ p.b = 1 ∧ p.c = 1 ∧ p.d = 1 := by
      clear hs lt e1 e2 e3 e4 e5 e6 e7
      omega
    clear hs small a
    right; right; cases p; cases q; simp only [evens,odds,Profile.mk.injEq] at *; omega
  · clear hs small
    left; cases p; cases q; simp only [Profile.mk.injEq] at *; omega
  · have a : 1 ≤ p.zero ∧ 1 ≤ p.ab ∧ 1 ≤ p.ac ∧ 1 ≤ p.ad := by omega
    have smallP : p.zero = 1 ∧ p.ab = 1 ∧ p.ac = 1 ∧ p.ad = 1 ∧
        p.a = 0 ∧ p.b = 0 ∧ p.c = 0 ∧ p.d = 0 := by
      clear hs gt e1 e2 e3 e4 e5 e6 e7
      omega
    clear hs small a
    right; left; cases p; cases q; simp only [evens,odds,Profile.mk.injEq] at *; omega

theorem even_score (k : ℕ) (a b c d t : ℝ) (i : Fin 3) :
    votes (evens k) a b c d t i =
    votes (evens 0) a b c d t i * model i a b (-c) (-d) t ^ k := by
  simp [votes,evens,pow_succ]
  ring

theorem odd_score (k : ℕ) (a b c d t : ℝ) (i : Fin 3) :
    votes (odds k) a b c d t i =
    votes (odds 0) a b c d t i * model i a b (-c) (-d) t ^ k := by
  simp [votes,odds]
  ring

end TreeChoice
