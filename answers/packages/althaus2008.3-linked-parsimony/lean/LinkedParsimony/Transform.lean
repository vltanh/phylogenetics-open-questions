module

public import LinkedParsimony.Minimum

set_option autoImplicit false

@[expose] public section

namespace LinkedParsimony
set_option maxHeartbeats 1200000

/-- A sequence of two-state transforms equals the dense min-plus product. -/
theorem transform_exact (cs : List CoordinateCost) (f : Cube cs.length → ℚ)
    (y : Cube cs.length) :
    transform cs f y = minimum (fun x => f x + kernel cs x y) := by
  induction cs with
  | nil =>
      apply le_antisymm
      · apply le_minimum
        intro x
        cases x
        simp [transform, kernel]
      · simpa [transform, kernel] using
          (minimum_le (fun x : Cube [].length => f x + kernel [] x y) ())
  | cons c cs ih =>
      rcases y with ⟨b, y⟩
      have h (a : Bool) :
          c a b + transform cs (fun x => f (a, x)) y =
          minimum (fun x => f (a, x) + kernel (c :: cs) (a, x) (b, y)) := by
        rw [ih]
        calc
          c a b + minimum (fun x => f (a, x) + kernel cs x y) =
              minimum (fun x => (f (a, x) + kernel cs x y) + c a b) := by
                rw [minimum_add]
                ring
          _ = minimum (fun x => f (a, x) + kernel (c :: cs) (a, x) (b, y)) := by
            apply minimum_congr
            intro x
            simp only [kernel]
            ring
      calc
        transform (c :: cs) f (b, y) =
            min (minimum (fun x => f (false, x) + kernel (c :: cs) (false, x) (b, y)))
                (minimum (fun x => f (true, x) + kernel (c :: cs) (true, x) (b, y))) := by
          exact congrArg₂ min (h false) (h true)
        _ = minimum (fun a =>
            minimum (fun x => f (a, x) + kernel (c :: cs) (a, x) (b, y))) :=
          (minimum_bool (fun a : Bool =>
            minimum (fun x : Cube cs.length => f (a, x) + kernel (c :: cs) (a, x) (b, y)))).symm
        _ = minimum (fun x => f x + kernel (c :: cs) x (b, y)) :=
          (minimum_pair (fun (a : Bool) (x : Cube cs.length) =>
            f (a, x) + kernel (c :: cs) (a, x) (b, y))).symm

theorem transform_work_exact (r : ℕ) : transformWork r = r * 2 ^ r := by
  induction r with
  | zero => simp [transformWork]
  | succ r ih =>
      simp only [transformWork, ih, Nat.pow_succ]
      ring

theorem fast_step_exact (cs : List CoordinateCost)
    (f e : Cube cs.length → ℚ) (x : Cube cs.length) :
    transform cs f x + e x =
      minimum (fun y => f y + kernel cs y x) + e x := by
  rw [transform_exact]

end LinkedParsimony
