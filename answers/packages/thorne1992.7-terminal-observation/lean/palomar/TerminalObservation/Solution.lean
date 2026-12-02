module

public import TerminalObservation.Main

@[expose] public section

open scoped BigOperators
noncomputable section

namespace TerminalObservationChallenge

open TerminalObservation

variable {A S K L : Type*} [Fintype A] [Fintype S] [Fintype K] [Fintype L]
  [DecidableEq S] [DecidableEq K] [DecidableEq L]
theorem silent_closure (P : Source A S) (Q : Channel A K) (R : Channel A L)
    (hP : stochasticSource P) (hQ : stochasticChannel Q) (hR : stochasticChannel R) :
    let E := weights (edgeWeight P Q R) (fun e => output e = (none, none))
    let C := ∑' k : ℕ, E ^ k
    Summable (fun k : ℕ => E ^ k) ∧
      (1 - E) * C = 1 ∧ C * (1 - E) = 1 := by
  exact TerminalObservation.silent_closure P Q R hP hQ hR

theorem forward_backward (P : Source A S) (Q : Channel A K) (R : Channel A L)
    (hP : stochasticSource P) (hQ : stochasticChannel Q) (hR : stochasticChannel R)
    (hCropQ : contiguous Q) (hCropR : contiguous R) (x y : List A) :
    let w := edgeWeight P Q R
    let u := jointInitial P Q R
    let t := jointStop (K := K) (L := L) P
    let E := weights w (fun e => output e = (none, none))
    let C := ∑' k : ℕ, E ^ k
    (∃ F B, recurrences u t w x y C F B) ∧
      ∀ F B, recurrences u t w x y C F B →
        (∀ G H, recurrences u t w x y C G H → ∀ cell ∈ grid x.length y.length,
          F cell = G cell ∧ B cell = H cell) ∧
        dotProduct (F (x.length, y.length)) t = observedMass u t w x y (fun _ => True) ∧
        dotProduct u (B (0, 0)) = observedMass u t w x y (fun _ => True) ∧
        ∀ (r : Side) (h : ℕ), 1 ≤ h → h ≤ tape r (x.length, y.length) →
          (∀ c, gridEvent w x y F B r h c =
            observedMass u t w x y (fun p => (markList p r)[h - 1]? = some c)) ∧
          (0 < observedMass u t w x y (fun _ => True) →
            ∑ c : Status, (gridEvent w x y F B r h c /
              observedMass u t w x y (fun _ => True)) = 1) := by
  exact TerminalObservation.forward_backward P Q R hP hQ hR hCropQ hCropR x y

theorem grid_size (m n : ℕ) :
    (grid m n).card = (m + 1) * (n + 1) := by
  exact TerminalObservation.grid_size m n

theorem endpoint_observation (p q : ℝ) (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) :
    let P := endpointSource p
    let Q := keepAll
    let R := endpointChannel q
    let w := edgeWeight P Q R
    let u := jointInitial P Q R
    let t := jointStop (K := Unit) (L := Fin 3) P
    stochasticSource P ∧
    stochasticChannel Q ∧ contiguous Q ∧
    stochasticChannel R ∧ contiguous R ∧
    (∀ x y : List Bool, observedMass u t w x y (fun _ => True) =
      if x = [false, true] ∧ y = [false, true] then endpointLaw p q true
      else if x = [false, true] ∧ y = [false] then endpointLaw p q false
      else 0) ∧
    observedMass u t w [false, true] [false]
      (fun path => (markList path .left)[1]? = some .censored) = p * (1 - q) := by
  exact TerminalObservation.endpoint_observation p q hp hq

theorem nonidentifiability :
    (∀ b, endpointLaw (1 / 2) (1 / 2) b = endpointLaw (1 / 3) (3 / 4) b) ∧
    endpointCensorPosterior (1 / 2) (1 / 2) = 1 / 3 ∧
    endpointCensorPosterior (1 / 3) (3 / 4) = 1 / 9 ∧
    endpointCensorPosterior (1 / 2) (1 / 2) ≠ endpointCensorPosterior (1 / 3) (3 / 4) := by
  exact TerminalObservation.nonidentifiability

end TerminalObservationChallenge
