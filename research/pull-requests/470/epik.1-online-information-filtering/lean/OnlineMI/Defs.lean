import Mathlib
set_option autoImplicit false
open scoped NNRat
namespace OnlineMI

abbrev Weight := ℚ≥0
abbrev Word (sigma : ℕ) := List (Fin sigma)

/-- One component is one (ghost, window) pair.  The source's sliding-window
    and both-ghost maximum is represented by `Fin components`. -/
abbrev Profiles (components sigma : ℕ) := Fin components → ℕ → Fin sigma → Weight

def wordProbability {C sigma : ℕ} (P : Profiles C sigma)
    (c : Fin C) : ℕ → Word sigma → Weight
  | _, [] => 1
  | j, a :: w => P c j a * wordProbability P c (j+1) w

def suffixProduct {C : ℕ} (bound : Fin C → ℕ → Weight)
    (c : Fin C) : ℕ → ℕ → Weight
  | _, 0 => 1
  | j, h+1 => bound c j * suffixProduct bound c (j+1) h

def lowerAt {C sigma : ℕ} (P : Profiles C sigma)
    (lo : Fin C → ℕ → Weight) (j : ℕ) (prefix : Word sigma)
    (h : ℕ) (c : Fin C) : Weight :=
  wordProbability P c j prefix * suffixProduct lo c (j+prefix.length) h

def upperAt {C sigma : ℕ} (P : Profiles C sigma)
    (hi : Fin C → ℕ → Weight) (j : ℕ) (prefix : Word sigma)
    (h : ℕ) (c : Fin C) : Weight :=
  wordProbability P c j prefix * suffixProduct hi c (j+prefix.length) h

def branchScore {C sigma : ℕ} (P : Profiles C sigma)
    (j : ℕ) (w : Word sigma) : Weight :=
  (Finset.univ : Finset (Fin C)).sup (fun c => wordProbability P c j w)

def branchLower {C sigma : ℕ} (P : Profiles C sigma)
    (lo : Fin C → ℕ → Weight) (j : ℕ) (p : Word sigma) (h : ℕ) : Weight :=
  (Finset.univ : Finset (Fin C)).sup (lowerAt P lo j p h)

def branchUpper {C sigma : ℕ} (P : Profiles C sigma)
    (hi : Fin C → ℕ → Weight) (j : ℕ) (p : Word sigma) (h : ℕ) : Weight :=
  (Finset.univ : Finset (Fin C)).sup (upperAt P hi j p h)

def filled (eps value : Weight) : Weight := max eps value

def active {C sigma : ℕ} (P : Profiles C sigma)
    (j : ℕ) (eps : Weight) (w : Word sigma) : Prop :=
  eps < branchScore P j w

/-- The logarithmic mutual-information functional is stated in the paper.
    Formalized search results below are parameterized by a proved upper
    envelope, rather than silently postulating a theorem about `Real.log`. -/
structure BoundCertificate (branches : ℕ) where
  information : (Fin branches → Weight) → ℝ
  envelope : (Fin branches → Weight) → (Fin branches → Weight) → ℝ
  sound : ∀ l u s, (∀ b, l b ≤ s b ∧ s b ≤ u b) →
    information s ≤ envelope l u

end OnlineMI
