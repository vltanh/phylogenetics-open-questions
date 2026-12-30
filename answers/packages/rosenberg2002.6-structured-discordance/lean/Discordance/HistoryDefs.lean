module

public import Discordance.RateDefs
public import Mathlib.Analysis.Convex.Basic

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset

namespace Discordance

/-- A kernel from the potential exchange pattern to latent history and reported category. -/
abbrev History (I H Y : Type*) := Finset I → H → Y → ℝ

variable {I O G X H Y : Type*}

/-- Ascertain a copy, generate a genealogy, mutate it and report a category. -/
structure Mechanism (I O G X Y : Type*) [Fintype O] [Fintype G] [Fintype X] [Fintype Y] where
  select : Finset I → O → ℝ
  genealogy : Finset I → O → G → ℝ
  mutation : Finset I → O → G → X → ℝ
  caller : X → Y → ℝ
  select_law : ∀ B, probLaw (select B)
  genealogy_law : ∀ B o, probLaw (genealogy B o)
  mutation_law : ∀ B o g, probLaw (mutation B o g)
  caller_law : ∀ x, probLaw (caller x)

def historyKernel [Fintype O] [Fintype G] [Fintype X] [Fintype Y]
    (M : Mechanism I O G X Y) : History I (O × G × X) Y := fun B h y =>
  M.select B h.1 * (M.genealogy B h.1 h.2.1 *
    (M.mutation B h.1 h.2.1 h.2.2 * M.caller h.2.2 y))

variable [Fintype H] [Fintype Y]

def valid (K : History I H Y) : Prop :=
  (∀ B h y, 0 ≤ K B h y) ∧ ∀ B, ∑ h, ∑ y, K B h y = 1

def report (K : History I H Y) (y : Y) (B : Finset I) : ℝ :=
  ∑ h, K B h y

def marked (D : Finset Y) (g K : History I H Y) (B : Finset I) : ℝ :=
  ∑ y ∈ D, ∑ h, K B h y * g B h y

def selected (D : Finset Y) (K : History I H Y) (B : Finset I) : ℝ :=
  ∑ y ∈ D, report K y B

variable {J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

def attribution (a : I → J → ℝ) (D : Finset Y) (g K : History I H Y)
    (t : J → ℝ) : ℝ :=
  responseAt a (marked D g K) t / responseAt a (selected D K) t

def dataLaw (a : I → J → ℝ) (K : History I H Y) (t : J → ℝ) (y : Y) : ℝ :=
  responseAt a (report K y) t

variable {I' H' : Type*} [Fintype I'] [DecidableEq I'] [Fintype H']

def matchesData (a : I → J → ℝ) (K : History I H Y)
    (b : I' → J → ℝ) (L : History I' H' Y) : Prop :=
  ∀ y n, degreeOf n ≤ 2^Fintype.card I + 2^Fintype.card I' - 2 →
    observation (survival a) (report K y) n = observation (survival b) (report L y) n

def fits (a : I → J → ℝ) (K : History I H Y)
    (b : I' → J → ℝ) (F : Set (History I' H' Y)) : Set (History I' H' Y) :=
  {L | L ∈ F ∧ valid L ∧ matchesData a K b L}

end Discordance
