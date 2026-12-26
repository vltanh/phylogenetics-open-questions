module
public import PairedMetricRooting.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace PairedMetricRooting
open Finset Filter
open scoped Classical

/-- The correct candidate is indexed by zero. -/
def safe (a b c η : ℝ) : Prop :=
  a = 0 ∧ 8*η < |b| ∧ 8*η < |c|

def failureFlag (a b c η : ℝ) : ℝ :=
  if safe a b c η then 0 else 1

def voteTotal {K N : ℕ} (vote : Fin K → Fin N → Fin 3) (v : Fin 3) : ℝ :=
  ∑ k, ∑ i, if vote k i = v then (1:ℝ) else 0

end PairedMetricRooting
