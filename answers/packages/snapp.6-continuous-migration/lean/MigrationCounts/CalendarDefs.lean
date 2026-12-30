module

public import MigrationCounts.RoutingDefs

@[expose] public noncomputable section

namespace MigrationCounts
open Finset

variable {D : Type*} [Fintype D] [DecidableEq D] {n : ℕ}

structure Period (D : Type*) [Fintype D] (n : ℕ) where
  R : Rates D
  C : Clock R n
  t : ℝ
  time_nn : 0 ≤ t
  P : Parents D
  K : ℕ
  tail : ratio (C.rate * t) K < 1

def schedule : List (Period D n) → Payoff D → Payoff D
  | [], f => f
  | s :: ss, f => epoch s.R s.C.rate s.t (route s.P (schedule ss f))

def loEpoch (s : Period D n) (f : Payoff D) (x : Counts D) : ℝ :=
  lower (s.C.rate * s.t) s.K (fun k => chain s.R s.C.rate k f x)

def hiEpoch (s : Period D n) (f : Payoff D) (x : Counts D) : ℝ :=
  upper (s.C.rate * s.t) s.K (fun k => chain s.R s.C.rate k f x)

def loSchedule : List (Period D n) → Payoff D → Payoff D
  | [], f => f
  | s :: ss, f => loEpoch s (route s.P (loSchedule ss f))

def hiSchedule : List (Period D n) → Payoff D → Payoff D
  | [], f => f
  | s :: ss, f => hiEpoch s (route s.P (hiSchedule ss f))

def budget : List (Period D n) → ℝ
  | [] => 0
  | s :: ss => allowance (s.C.rate * s.t) s.K + budget ss

def likelihood {R : Rates D} (C : Clock R n) (ss : List (Period D n)) : Payoff D :=
  schedule ss (stationary R C.rate)

def lowerLikelihood {R : Rates D} (C : Clock R n) (ss : List (Period D n)) (k : ℕ) : Payoff D :=
  loSchedule ss (chain R C.rate k terminal)

def upperLikelihood {R : Rates D} (C : Clock R n) (ss : List (Period D n)) (k : ℕ) : Payoff D :=
  hiSchedule ss (chain R C.rate k (fun _ => 1))

end MigrationCounts
