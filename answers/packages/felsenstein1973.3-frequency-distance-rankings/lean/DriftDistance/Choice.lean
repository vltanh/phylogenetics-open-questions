module
public import DriftDistance.Defs
@[expose] public noncomputable section
namespace DriftDistance
open Finset

abbrev Trial := Obs (Count 4)
abbrev Policy := Trial → I → ℝ
def Stochastic (q : Policy) := (∀ v i, 0 ≤ q v i) ∧ ∀ v, ∑ i,q v i=1

def reward (T : ℕ) (hit : Bool) (v : Trial) (i : I) : ℚ :=
  let L := Pr (2:Count 4) T 1 v
  if hit then if i ∈ best L then ∑ j,L j else 0 else L i

def payout (q : Policy) (T : ℕ) (hit : Bool) : ℝ :=
  ∑ x,∑ y,∑ z,let v : Trial := ⟨x,y,z⟩; ∑ i,q v i * reward T hit v i / 3

def refPay (q : Policy) (T : ℕ) (W : Trial → Finset I) : ℝ :=
  ∑ x,∑ y,∑ z,let v : Trial := ⟨x,y,z⟩
               ∑ i,q v i * (if i ∈ W v then (∑ j,Pr (2:Count 4) T 1 v j) else (0:ℚ)) / 3

def jointMax (v : Trial) (hit : Bool) : ℚ :=
  let w := fun i => reward 3 hit v i + reward 2 hit v i
  max (w 0) (max (w 1) (w 2))

def limitSum (hit : Bool) : ℚ := ∑ x,∑ y,∑ z,jointMax ⟨x,y,z⟩ hit / 3

def benchmark (hit : Bool) (T : ℕ) (C : Trial → Finset I) : ℚ :=
  if hit then agreement (2:Count 4) T 1 C (fun v => best (Pr 2 T 1 v))
  else success (2:Count 4) T 1 C

def margin (hit : Bool) : ℚ :=
  if hit then 52484319/2147483648 else 411759/268435456

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 32768 in
theorem benchmark_gap (hit : Bool) :
    benchmark hit 3 chordOut + benchmark hit 2 kurOut = limitSum hit + margin hit := by
  cases hit <;> decide +kernel

end DriftDistance
