module

public import LocusQuartets.Selection

@[expose] public noncomputable section

namespace LocusQuartets

/-- A central interval added above the two subtrees. The before and after
lengths are a and a+d. -/
structure Extension where
  t : ℝ
  a : ℝ
  d : ℝ
  time : 0 < t
  start : 0 ≤ a
  longer : 0 < d
  short : a + d ≤ t

abbrev Curve := ℝ → ℝ → (k : ℕ) → Menu k

namespace Rates

variable (p : Rates)

/-- Each side has a long segment and a terminal fringe of length t³. -/
def span (t s : ℝ) := s + t + t^3

def mass (t s : ℝ) (k : ℕ) := proposals (p.rate * span t s) k

def response (g : Curve) (t s : ℝ) : ℝ :=
  ∑' k, p.mass t s k * (g t s k).run id

def carried (u : Extension) (k : ℕ) :=
  Real.exp (-p.rate*u.d) * p.mass u.t u.a k

def fresh (u : Extension) (k : ℕ) :=
  p.mass u.t (u.a + u.d) k - p.carried u k

def pairClock (k : ℕ) := ((k+1 : ℝ)*p.n)^2 * p.coal

def additional (u : Extension) (agg : Bool) (silent clock : Menu 1)
    (f : ℝ → ℝ) :=
  guardClock p.clock (span u.t (u.a+u.d))
    (2*p.hit * shared agg true .xy f + (1-2*p.hit) * silent.cycle f) (clock.run f)

/-- A fresh interval with no locus proposal leaves the genealogy unchanged
until an ordinary pair clock rings. A sole proposal in the fresh interval
can hit either side. All other fresh-proposal outcomes may vary freely. -/
def Extends (agg : Bool) (g : Curve) : Prop :=
  (∀ t s, 0 < t → 0 ≤ s → s ≤ t → ∀ f, (g t s 0).run f =
    guardClock (2*p.coal) s (fair f) (f 1)) ∧
  ∀ (u : Extension) (k : ℕ), 1 ≤ k →
    ∃ (merge new : Menu k) (silent clock : Menu 1), ∀ f,
      p.mass u.t (u.a + u.d) k * (g u.t (u.a + u.d) k).run f =
        p.carried u k * guardClock (p.pairClock k) u.d
          ((g u.t u.a k).run f) (merge.run f) +
        p.fresh u k * (if k = 1 then p.additional u agg silent clock f else new.run f)

end Rates

end LocusQuartets
