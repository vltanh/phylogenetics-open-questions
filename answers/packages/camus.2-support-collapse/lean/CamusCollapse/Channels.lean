module
public import CamusCollapse.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace CamusCollapse
open Finset Filter
open scoped Classical


def high (x : ℝ) : Vector :=
  fun i => (1 - x) * (17/25 * trueLaw i) + x * harmHigh i

def miscall : Label → Label := ![2, 0, 0]

def full (x : ℝ) := estimated (high x) miscall

def correct (h : Vector) : ℝ :=
  ∑ i, (h i + (11/20) * (trueLaw i - h i))

def channel (h : Vector) (w : Label → Label) : Prop :=
  (∀ i, 0 ≤ h i ∧ h i ≤ trueLaw i ∧ w i ≠ i) ∧
  (∀ i, (11/20) * (trueLaw i - h i) + (9/20) * (trueLaw i - h i) = trueLaw i - h i) ∧
  (∑ i, (11/20) * (trueLaw i - h i)) = 11/20 * (1 - ∑ i, h i) ∧
  distribution (estimated h w)

def better (v : Vector) (S : Finset Label) : Prop :=
  (∑ i ∈ S ∩ {0}, v i) < ∑ i ∈ S ∩ {0, 1}, v i

def outcome (b : Prop) [Decidable b] : Finset Label := if b then {0, 1} else {0}

end CamusCollapse
