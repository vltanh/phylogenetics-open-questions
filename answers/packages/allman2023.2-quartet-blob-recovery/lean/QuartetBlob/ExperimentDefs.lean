module

public import QuartetBlob.SampleDefs

set_option autoImplicit false

@[expose] public section

namespace QuartetBlob

/-- Index i is the hybrid at taxon 2i+3. -/
def handle (i : ℕ) := 4*i+7

def blade (i : ℕ) (f : Bool) : Chord :=
  if f then (4*i+4,handle i) else (1,4*i+6)

def ears (q : ℕ) : Finset ℕ := insert 0 ((Finset.range q).image fun i => 2*i+3)

def privateKey (n : ℕ) [NeZero n] (i : ℕ) : Key n :=
  (pos n (2*i+2),pos n (2*i+4))

def revealed {q m : ℕ} (w : Fin q → Fin m → Bool) (i : Fin q) :=
  ∃ j, w i j = true

noncomputable def answers {q m : ℕ} (history : Fin q → Fin m → Bool)
    (bits : Fin q → Bool) (i : Fin q) : Bool := by
  classical
  exact if revealed history i then bits i else false

noncomputable def historyMass {q m : ℕ} (t : ℝ) (w : Fin q → Fin m → Bool) : ℝ :=
  ∏ i, trialMass t (w i)

end QuartetBlob
