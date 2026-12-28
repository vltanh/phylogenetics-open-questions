module

public import FunnelLaws

set_option autoImplicit false

@[expose] public section

namespace FunnelLawsChallenge

open FunnelLaws
open Finset
open scoped BigOperators Classical

theorem arm_formula (A : Arm) (m u : ℝ) :
    A.run m u = (A.mass - A.hold)*m + A.hold*u := by
  exact FunnelLaws.arm_formula A m u

theorem collapse_arm (A : Arm) (h : A.valid) :
    0 < A.hold ∧ A.hold < A.mass ∧ A.collapse.valid ∧
    A.collapse.mass = A.mass ∧ A.collapse.hold = A.hold := by
  exact FunnelLaws.collapse_arm A h

theorem same_law {Ω : Type} (P Q : Routes) (K : Kernel Ω)
    (hp : P.valid) (hq : Q.valid) (eq : P.summary = Q.summary) :
    law P K = law Q K := by
  exact FunnelLaws.same_law P Q K hp hq eq

theorem compress_law {Ω : Type} (P : Routes) (K : Kernel Ω) (hp : P.valid) :
    P.collapse.valid ∧ P.collapse.summary = P.summary ∧ law P.collapse K = law P K := by
  exact FunnelLaws.compress_law P K hp

theorem quartet_inverse (x z : ℝ) (P Q : Routes) (hx : x < 1)
    (hp : P.valid) (hq : Q.valid) :
    quartets x P = quartets z Q ↔ x = z ∧ P.summary = Q.summary := by
  exact FunnelLaws.quartet_inverse x z P Q hx hp hq

theorem push_margins {Ω : Type} [Fintype Ω] (P : Routes) (K : Kernel Ω)
    (read : Fin 5 → Ω → Fin 3) (q : Fin 5) (i : Fin 3) :
    margin read (law P K) q i = law P (marginals read K) (q,i) := by
  exact FunnelLaws.push_margins P K read q i

theorem quartet_table (P : Routes) (x : ℝ) (hp : P.valid) (q : Fin 5) (i : Fin 3) :
    law P (cut x) (q,i) = quartets x P q i := by
  exact FunnelLaws.quartet_table P x hp q i

theorem full_iff {Ω : Type} [Fintype Ω] (x : ℝ) (P Q : Routes) (K : Kernel Ω)
    (read : Fin 5 → Ω → Fin 3) (hx : x < 1) (hp : P.valid) (hq : Q.valid)
    (hm : marginals read K = cut x) :
    law P K = law Q K ↔ P.summary = Q.summary := by
  exact FunnelLaws.full_iff x P Q K read hx hp hq hm

theorem all_levels {Ω : Type} (P : Routes) (K : Kernel Ω) (hp : P.valid) (n : ℕ) :
    ∃ Q : Routes, Q.valid ∧ Q.b.sites.card = n+1 ∧ Q.a.sites.card = 1 ∧
      Q.summary = P.summary ∧ law Q K = law P K := by
  exact FunnelLaws.all_levels P K hp n

theorem average_success {Ω I : Type} [Fintype Ω] [Fintype I]
    (P : Routes) (K : Kernel Ω) (hp : P.valid)
    (Q : I → Routes) (ok : ∀ i, (Q i).valid) (same : ∀ i, (Q i).summary = P.summary)
    (decideLevel : Ω → I → ℝ)
    (norm : ∑ o, law P K o = 1) (sum : ∀ o, ∑ i, decideLevel o i = 1) :
    (∑ i, ∑ o, law (Q i) K o * decideLevel o i) = 1 := by
  exact FunnelLaws.average_success P K hp Q ok same decideLevel norm sum

theorem ramp_formula (S : Finset ℝ) (w : ℝ → ℝ) (z : ℝ) (hz : 0 < z) :
    z * (∑ t ∈ S, w t * max 0 (1-t/z)) = ramp S w z := by
  exact FunnelLaws.ramp_formula S w z hz

theorem ramp_second (S : Finset ℝ) (w : ℝ → ℝ) (s h : ℝ) (hs : s ∈ S)
    (hp : 0 < h) (sep : ∀ t ∈ S, t ≠ s → h ≤ |t-s|) :
    ramp S w (s+h) - 2*ramp S w s + ramp S w (s-h) = h * w s := by
  exact FunnelLaws.ramp_second S w s h hs hp sep

theorem times_recover (S : Finset ℝ) (v w : ℝ → ℝ) (l r : ℝ)
    (bound : ∀ t ∈ S, l < t ∧ t < r)
    (eq : ∀ z ∈ Set.Icc l r, ramp S v z = ramp S w z) :
    ∀ s ∈ S, v s = w s := by
  exact FunnelLaws.times_recover S v w l r bound eq

theorem times_stability (S : Finset ℝ) (v w : ℝ → ℝ) (s h ε : ℝ) (hs : s ∈ S)
    (hp : 0 < h) (sep : ∀ t ∈ S, t ≠ s → h ≤ |t-s|)
    (left : |ramp S v (s-h) - ramp S w (s-h)| ≤ ε)
    (mid : |ramp S v s - ramp S w s| ≤ ε)
    (right : |ramp S v (s+h) - ramp S w (s+h)| ≤ ε) :
    h * |v s - w s| ≤ 4*ε := by
  exact FunnelLaws.times_stability S v w s h ε hs hp sep left mid right

end FunnelLawsChallenge
