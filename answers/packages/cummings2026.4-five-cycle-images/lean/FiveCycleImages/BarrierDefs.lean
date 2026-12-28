module

public import FiveCycleImages.FullDefs

@[expose] public noncomputable section

namespace FiveCycleImages


/-- The affine coordinates from row B used for signs in each reading order. -/
structure Signals where
  s : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  f : ℝ

def signals (u : CF) : Signals :=
  let q := reduce0 u
  ⟨18*(u 9-u 10), q 0, q 1, q 2, q 3, q 5⟩

def Signals.mass (q : Signals) : ℝ := q.d - q.b*q.a

def Signals.left (q : Signals) : ℝ := (1-q.b)*q.c + q.mass

def Signals.mid (q : Signals) : ℝ := (1-q.b)*q.f + q.mass

def Signals.center (q : Signals) : ℝ := q.d - q.b*(q.a + q.f)

def Signals.delta (q : Signals) : ℝ :=
  q.mass*q.left^2 - q.b*q.mid^3

def Signals.excess (q : Signals) : ℝ :=
  q.s*(1-q.b)*q.left^6 - q.b*(3*q.mid*(q.left^2-q.mid^2)*q.left^4 +
    q.b^2*(q.a-q.d)*(q.left^6-q.mid^6))

/-- A strict polynomial certificate for one root against every alternate root. -/
def window (j : Row) (u : CF) : Prop :=
  let q := signals u
  match j with
  | .B => 0 < q.s ∧ 0 < q.excess
  | .C => q.s < 0
  | .AB => 0 < q.s ∧ q.delta < 0
  | .BC => 0 < q.s ∧ 0 < q.delta
  | .CD => 0 < q.center ∧ 0 < (signals (mirror u)).center

end FiveCycleImages
