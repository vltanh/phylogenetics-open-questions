module

public import MigrationCounts.CalendarDefs

@[expose] public noncomputable section

namespace MigrationCounts
open Finset

variable {D : Type*} [Fintype D] [DecidableEq D]

def flip (x : Counts D) (i : Tag D) : Counts D := gain (lose x i) (other i)

def siteRow (R : Rates D) (x : Counts D) (i : Tag D) (f : Payoff D) : ℝ :=
  R.reset i * f (flip x i) - R.reset (other i) * f x +
  R.coal i.1 / 2 * ((((x i - 1 : ℕ) : ℝ) * (f (lose x i) - f x)) - x (other i) * f x) +
  ∑ d, R.jump i.1 d * (f (move x i d) - f x)

def siteGenerator (R : Rates D) (f : Payoff D) (x : Counts D) : ℝ :=
  ∑ i, (x i : ℝ) * siteRow R x i f

def siteStep (R : Rates D) (c : ℝ) (f : Payoff D) (x : Counts D) :=
  (c * f x + siteGenerator R f x) / c

def siteEpoch (R : Rates D) (c t : ℝ) (f : Payoff D) (x : Counts D) :=
  blend (c*t) fun k => (siteStep R c)^[k] f x

def siteSchedule {n : ℕ} : List (Period D n) → Payoff D → Payoff D
  | [], f => f
  | s :: ss, f => siteEpoch s.R s.C.rate s.t (route s.P (siteSchedule ss f))

end MigrationCounts
