module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

set_option autoImplicit false

@[expose] public section

namespace FunnelLaws
open Finset
noncomputable section
open scoped Classical

/-- Distinct survival factors and total routing weights at them. -/
structure Arm where
  sites : Finset ℝ
  weight : ℝ → ℝ

def Arm.valid (A : Arm) :=
  A.sites.Nonempty ∧ ∀ s ∈ A.sites, 0 < s ∧ s < 1 ∧ 0 < A.weight s

def Arm.mass (A : Arm) := ∑ s ∈ A.sites, A.weight s

def Arm.hold (A : Arm) := ∑ s ∈ A.sites, A.weight s * s

/-- The first argument is the value after a merger and the second after survival. -/
def Arm.run (A : Arm) (m u : ℝ) :=
  ∑ s ∈ A.sites, A.weight s * ((1-s)*m+s*u)

def Arm.collapse (A : Arm) : Arm := ⟨{A.hold / A.mass}, fun _ => A.mass⟩

structure Routes where
  b : Arm
  a : Arm

def Routes.valid (P : Routes) := P.b.valid ∧ P.a.valid ∧ P.b.mass + P.a.mass = 1

def Routes.collapse (P : Routes) : Routes := ⟨P.b.collapse, P.a.collapse⟩

def Routes.summary (P : Routes) := (P.b.mass, P.b.hold, P.a.hold)

/-- The continuation after reaching the backbone, by arm and merger status. -/
structure Kernel (Ω : Type) where
  bMerged : Ω → ℝ
  bApart : Ω → ℝ
  aMerged : Ω → ℝ
  aApart : Ω → ℝ

def law {Ω : Type} (P : Routes) (K : Kernel Ω) (o : Ω) :=
  P.b.run (K.bMerged o) (K.bApart o) + P.a.run (K.aMerged o) (K.aApart o)

def tri (u v : ℝ) : Fin 3 → ℝ :=
  fun i => (1-u-v)/3 + if i = 0 then u else if i = 2 then v else 0

/-- Resolution order 12|34, 13|24, 14|23 on bcda, hcda, hbda, hbca, hbcd. -/
def quartets (x : ℝ) (P : Routes) (q : Fin 5) : Fin 3 → ℝ :=
  match q.val with
  | 0 => tri (1-x) 0
  | 1 => tri (P.b.mass * (1-x)) (P.a.mass - P.a.hold)
  | 2 => tri (P.b.mass - x * P.b.hold) (P.a.mass - P.a.hold)
  | 3 => tri (P.b.mass - P.b.hold) (P.a.mass - x * P.a.hold)
  | _ => tri (P.b.mass - P.b.hold) (P.a.mass * (1-x))

def margin {Ω : Type} [Fintype Ω] (read : Fin 5 → Ω → Fin 3) (f : Ω → ℝ)
    (q : Fin 5) (i : Fin 3) := ∑ o, if read q o = i then f o else 0

/-- Transformed cumulative pair probabilities on an exponential time scale. -/
def ramp (S : Finset ℝ) (w : ℝ → ℝ) (z : ℝ) := ∑ t ∈ S, w t * max 0 (z-t)

def cut (x : ℝ) : Kernel (Fin 5 × Fin 3) where
  bMerged z := (if z.1.val ≤ 1 then tri (1-x) 0 else tri 1 0) z.2
  bApart z := (if z.1.val ≤ 2 then tri (1-x) 0 else tri 0 0) z.2
  aMerged z := (if z.1.val = 0 then tri (1-x) 0 else if z.1.val = 4 then
                 tri 0 (1-x) else tri 0 1) z.2
  aApart z := (if z.1.val = 0 then tri (1-x) 0 else if z.1.val ≥ 3 then
                tri 0 (1-x) else tri 0 0) z.2

def marginals {Ω : Type} [Fintype Ω] (read : Fin 5 → Ω → Fin 3) (K : Kernel Ω) :
    Kernel (Fin 5 × Fin 3) where
  bMerged z := margin read K.bMerged z.1 z.2
  bApart z := margin read K.bApart z.1 z.2
  aMerged z := margin read K.aMerged z.1 z.2
  aApart z := margin read K.aApart z.1 z.2

end
end FunnelLaws
