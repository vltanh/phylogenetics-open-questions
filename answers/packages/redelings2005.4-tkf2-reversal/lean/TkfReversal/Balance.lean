import TkfReversal.Reversal

noncomputable section
open scoped BigOperators Classical

namespace TkfReversal

theorem gapPath_append (T : Bool → Bool → ℝ) (x z y : Bool) (g : List Bool) :
    gapPath T x (g ++ [z]) y = gapPath T x g z * T z y := by
  induction g generalizing x with
  | nil => rfl
  | cons b bs ih => simp [gapPath, ih, mul_assoc]

theorem gapPath_reverse (T : Bool → Bool → ℝ)
    (hT : T true true = T false false) (x y : Bool) (g : List Bool) :
    gapPath T (!y) (reverseGap g) (!x) = gapPath T x g y := by
  have hedge : ∀ a b, T (!b) (!a) = T a b := by
    intro a b
    cases a <;> cases b <;> simp_all
  induction g generalizing x with
  | nil => simpa [reverseGap, gapPath] using hedge x y
  | cons b bs ih =>
      simp only [reverseGap, List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
      rw [gapPath_append]
      change gapPath T (!y) (reverseGap bs) (!b) * T (!b) (!x) =
        T x b * gapPath T b bs y
      rw [ih, hedge]
      exact mul_comm _ _

theorem gapTail_append (T : Bool → Bool → ℝ) (z : Bool → ℝ)
    (x y : Bool) (g : List Bool) :
    gapTail T z x (g ++ [y]) = gapPath T x g y * z y := by
  induction g generalizing x with
  | nil => rfl
  | cons b bs ih => simp [gapTail, gapPath, ih, mul_assoc]

theorem scalarGap_cons_append (d : ℝ) (a z : Bool → ℝ) (T : Bool → Bool → ℝ)
    (x y : Bool) (g : List Bool) :
    scalarGapWeight d a z T (x :: (g ++ [y])) =
      (a x * z y) * gapPath T x g y := by
  rw [scalarGapWeight, gapTail_append]
  ring

theorem scalarGap_reversal (d : ℝ) (a z : Bool → ℝ) (T : Bool → Bool → ℝ)
    (hT : T true true = T false false)
    (hab : a true * z true = a false * z false) (g : List Bool) :
    scalarGapWeight d a z T (reverseGap g) = scalarGapWeight d a z T g := by
  have hboundary : ∀ x y, a (!y) * z (!x) = a x * z y := by
    intro x y
    cases x <;> cases y <;> simp_all
  refine List.bidirectionalRecOn g ?_ ?_ ?_
  · rfl
  · intro x
    simpa [reverseGap, scalarGapWeight, gapTail] using hboundary x x
  · intro x g y _
    have hshape : reverseGap (x :: (g ++ [y])) =
        (!y) :: (reverseGap g ++ [!x]) := by
      simp [reverseGap, List.reverse_cons, List.reverse_append, List.map_append]
    rw [hshape, scalarGap_cons_append, scalarGap_cons_append,
      hboundary, gapPath_reverse T hT]

theorem scalarGap_criterion (d : ℝ) (a z : Bool → ℝ) (T : Bool → Bool → ℝ)
    (hne : a true * z true ≠ 0) :
    (∀ g, scalarGapWeight d a z T (reverseGap g) = scalarGapWeight d a z T g) ↔
      T true true = T false false ∧ a true * z true = a false * z false := by
  constructor
  · intro h
    have h1 : a false * z false = a true * z true := by
      simpa [reverseGap, scalarGapWeight, gapTail] using h [true]
    have h2 : a false * (T false false * z false) =
        a true * (T true true * z true) := by
      simpa [reverseGap, scalarGapWeight, gapTail] using h [true, true]
    have hloops : (a true * z true) * T false false =
        (a true * z true) * T true true := by
      calc
        (a true * z true) * T false false =
            (a false * z false) * T false false := by rw [h1]
        _ = a false * (T false false * z false) := by ring
        _ = a true * (T true true * z true) := h2
        _ = (a true * z true) * T true true := by ring
    exact ⟨(mul_left_cancel₀ hne hloops).symm, h1.symm⟩
  · rintro ⟨hT, hab⟩ g
    exact scalarGap_reversal d a z T hT hab g

theorem gapWeight_reversal (K : Kernel) (hK : Balanced K)
    (left right : Bool) (g : List Bool) :
    gapWeight K left right (reverseGap g) = gapWeight K left right g := by
  exact scalarGap_reversal _ _ _ _ hK.1 (hK.2 left right) g

theorem kernel_gap_criterion (K : Kernel)
    (hne : leftEntry K false .insert * rightExit K false .insert ≠ 0) :
    (∀ left right g, gapWeight K left right (reverseGap g) = gapWeight K left right g) ↔
      Balanced K := by
  constructor
  · intro h
    have hfirst := (scalarGap_criterion (directWeight K false false)
      (fun b => leftEntry K false (gapState b))
      (fun b => rightExit K false (gapState b))
      (fun a b => K.step (gapState a) (gapState b)) hne).1 (h false false)
    refine ⟨hfirst.1, ?_⟩
    intro left right
    have hs := h left right [true]
    simpa [gapWeight, reverseGap, scalarGapWeight, gapTail, gapState] using hs.symm
  · intro hK left right g
    exact gapWeight_reversal K hK left right g

theorem geometricLift_balanced (K : Kernel) (hK : Balanced K) (r : ℝ) :
    Balanced (geometricLift r K) := by
  refine ⟨?_, ?_⟩
  · simp [geometricLift, hK.1]
  · intro left right
    cases left <;> cases right
    · simpa [leftEntry, rightExit, geometricLift, mul_assoc, mul_left_comm, mul_comm]
        using congrArg (fun x : ℝ => (1 - r) * x) (hK.2 false false)
    · simpa [leftEntry, rightExit, geometricLift, mul_assoc, mul_left_comm, mul_comm]
        using congrArg (fun x : ℝ => (1 - r) * x) (hK.2 false true)
    · simpa [leftEntry, rightExit, geometricLift, mul_assoc, mul_left_comm, mul_comm]
        using congrArg (fun x : ℝ => (1 - r) * ((1 - r) * x)) (hK.2 true false)
    · simpa [leftEntry, rightExit, geometricLift, mul_assoc, mul_left_comm, mul_comm]
        using congrArg (fun x : ℝ => (1 - r) * ((1 - r) * x)) (hK.2 true true)

end TkfReversal
