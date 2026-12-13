import Mathlib

noncomputable section

set_option autoImplicit false

namespace FIDQuartets

open scoped BigOperators

/-- A leaf mask records the subset of the four leaves emitting a letter. -/
abbrev LeafMask := Fin 4 → Bool

/-- The finite transition table before multiplication by the right-marker weight. -/
structure Scan (S E : Type) where
  mask : E → LeafMask
  transition : S → E → S → ℝ
  initial : S
  marker : E

noncomputable def Scan.silentMatrix {S E : Type} [Fintype E]
    (scan : Scan S E) : Matrix S S ℝ := by
  classical
  exact fun i j => ∑ e, if scan.mask e = (fun _ => false) then scan.transition i e j else 0

def Scan.markerWeight {S E : Type} [Fintype S] (scan : Scan S E) (i : S) : ℝ :=
  ∑ j, scan.transition i scan.marker j

def rowMass {S : Type} [Fintype S] (A : Matrix S S ℝ) (i : S) : ℝ :=
  ∑ j, A i j

def partialClosure {S : Type} [Fintype S] [DecidableEq S]
    (A : Matrix S S ℝ) (M : ℕ) : Matrix S S ℝ :=
  ∑ n ∈ Finset.range (M + 1), A ^ n

/-- Disjoint exit classes split the omitted successful path mass. -/
noncomputable def omittedWeight {E : Type} (flux completion : E → ℝ) : ℝ :=
  ∑' e, flux e * completion e

/-- A profile enclosure covers the maximum on a nonempty finite fit grid. -/
def profileEnclosure {G : Type} (grid : Finset G)
    (score : G → ℝ) (lower upper : ℝ) : Prop :=
  (∀ g ∈ grid, score g ≤ upper) ∧ (∃ g ∈ grid, lower ≤ score g)

/-- The two values bound the penalties for the topologies still under consideration. -/
def voteEnclosure {Q T A : Type} (possible : Q → T → Prop)
    (penalty : Q → A → T → ℝ) (lo hi : Q → A → ℝ) : Prop :=
  ∀ q a t, possible q t → lo q a ≤ penalty q a t ∧ penalty q a t ≤ hi q a

def finiteFIDLengthMean (m rate t : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) + m * rate * t +
    (m - 1) * (1 - Real.exp (-(rate * t))) * (if n = 0 then 0 else 1)

end FIDQuartets
