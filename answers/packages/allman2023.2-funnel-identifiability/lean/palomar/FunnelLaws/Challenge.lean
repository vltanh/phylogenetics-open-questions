module

public import FunnelLaws.Defs

set_option autoImplicit false

@[expose] public section

namespace FunnelLawsChallenge

open FunnelLaws
open Finset
open scoped BigOperators Classical

theorem arm_formula (A : Arm) (m u : ℝ) :
    A.run m u = (A.mass - A.hold)*m + A.hold*u := by
  sorry

theorem collapse_arm (A : Arm) (h : A.valid) :
    0 < A.hold ∧ A.hold < A.mass ∧ A.collapse.valid ∧
    A.collapse.mass = A.mass ∧ A.collapse.hold = A.hold := by
  sorry

theorem same_law {Ω : Type} (P Q : Routes) (K : Kernel Ω)
    (hp : P.valid) (hq : Q.valid) (eq : P.summary = Q.summary) :
    law P K = law Q K := by
  sorry

theorem compress_law {Ω : Type} (P : Routes) (K : Kernel Ω) (hp : P.valid) :
    P.collapse.valid ∧ P.collapse.summary = P.summary ∧ law P.collapse K = law P K := by
  sorry

theorem quartet_inverse (x z : ℝ) (P Q : Routes) (hx : x < 1)
    (hp : P.valid) (hq : Q.valid) :
    quartets x P = quartets z Q ↔ x = z ∧ P.summary = Q.summary := by
  sorry

theorem push_margins {Ω : Type} [Fintype Ω] (P : Routes) (K : Kernel Ω)
    (read : Fin 5 → Ω → Fin 3) (q : Fin 5) (i : Fin 3) :
    margin read (law P K) q i = law P (marginals read K) (q,i) := by
  sorry

theorem quartet_table (P : Routes) (x : ℝ) (hp : P.valid) (q : Fin 5) (i : Fin 3) :
    law P (cut x) (q,i) = quartets x P q i := by
  sorry

theorem full_iff {Ω : Type} [Fintype Ω] (x : ℝ) (P Q : Routes) (K : Kernel Ω)
    (read : Fin 5 → Ω → Fin 3) (hx : x < 1) (hp : P.valid) (hq : Q.valid)
    (hm : marginals read K = cut x) :
    law P K = law Q K ↔ P.summary = Q.summary := by
  sorry

theorem all_levels {Ω : Type} (P : Routes) (K : Kernel Ω) (hp : P.valid) (n : ℕ) :
    ∃ Q : Routes, Q.valid ∧ Q.b.sites.card = n+1 ∧ Q.a.sites.card = 1 ∧
      Q.summary = P.summary ∧ law Q K = law P K := by
  sorry

theorem average_success {Ω I : Type} [Fintype Ω] [Fintype I]
    (P : Routes) (K : Kernel Ω) (hp : P.valid)
    (Q : I → Routes) (ok : ∀ i, (Q i).valid) (same : ∀ i, (Q i).summary = P.summary)
    (decideLevel : Ω → I → ℝ)
    (norm : ∑ o, law P K o = 1) (sum : ∀ o, ∑ i, decideLevel o i = 1) :
    (∑ i, ∑ o, law (Q i) K o * decideLevel o i) = 1 := by
  sorry

theorem ramp_formula (S : Finset ℝ) (w : ℝ → ℝ) (z : ℝ) (hz : 0 < z) :
    z * (∑ t ∈ S, w t * max 0 (1-t/z)) = ramp S w z := by
  sorry

theorem ramp_second (S : Finset ℝ) (w : ℝ → ℝ) (s h : ℝ) (hs : s ∈ S)
    (hp : 0 < h) (sep : ∀ t ∈ S, t ≠ s → h ≤ |t-s|) :
    ramp S w (s+h) - 2*ramp S w s + ramp S w (s-h) = h * w s := by
  sorry

theorem times_recover (S : Finset ℝ) (v w : ℝ → ℝ) (l r : ℝ)
    (bound : ∀ t ∈ S, l < t ∧ t < r)
    (eq : ∀ z ∈ Set.Icc l r, ramp S v z = ramp S w z) :
    ∀ s ∈ S, v s = w s := by
  sorry

theorem times_stability (S : Finset ℝ) (v w : ℝ → ℝ) (s h ε : ℝ) (hs : s ∈ S)
    (hp : 0 < h) (sep : ∀ t ∈ S, t ≠ s → h ≤ |t-s|)
    (left : |ramp S v (s-h) - ramp S w (s-h)| ≤ ε)
    (mid : |ramp S v s - ramp S w s| ≤ ε)
    (right : |ramp S v (s+h) - ramp S w (s+h)| ≤ ε) :
    h * |v s - w s| ≤ 4*ε := by
  sorry

end FunnelLawsChallenge
