module

public import GTRQuarnets.EqualInput
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace GTRQuarnets

namespace F81

variable {X : Type} [Fintype X]
  {pi : X → ℝ} {f g : X → ℝ} {s t : ℝ}

theorem step_one (pi f : X → ℝ) (x : X) : step pi 1 f x = f x := by
  unfold step
  ring

theorem affine (mass : ∑ x, pi x = 1) (x : X) (t a b c : ℝ) (f g : X → ℝ) :
    step pi t (fun y => a * f y + b * g y + c) x =
      a * step pi t f x + b * step pi t g x + c := by
  have he := step_linear pi (fun y => a * f y + b * g y) (fun _ => c) 1 1 t x
  simpa only [one_mul, step_linear pi f g, step_const mass] using he

theorem split_step (mass : ∑ x, pi x = 1) (x : X) (t : ℝ) (f g : X → ℝ) (p : X) :
    step pi t (fun q => (f p + f q) / 2 * ((g p + g q) / 2)) x =
      f p * g p / 4 + f p / 4 * step pi t g x +
        g p / 4 * step pi t f x + step pi t (fun q => f q * g q) x / 4 := by
  have e : (fun q => (f p + f q) / 2 * ((g p + g q) / 2)) =
      (fun q => (1 / 4) * (f q * g q) +
        1 * (f p / 4 * g q + g p / 4 * f q + f p * g p / 4)) := by
    funext q
    ring
  rw [e, step_linear pi (fun q => f q * g q), affine mass x t _ _ _ g f]
  ring

theorem independent_switches (mass : ∑ x, pi x = 1) (x : X) (t : ℝ) (f g : X → ℝ) :
    step pi t (fun p => step pi t (fun q => (f p + f q) / 2 * ((g p + g q) / 2)) x) x =
      step pi t (fun p => f p * g p) x / 2 + step pi t f x * step pi t g x / 2 := by
  simp only [split_step mass x t f g]
  have e : (fun p => f p * g p / 4 + f p / 4 * step pi t g x +
        g p / 4 * step pi t f x + step pi t (fun q => f q * g q) x / 4) =
      (fun p => (1 / 4) * (f p * g p) +
        1 * (step pi t g x / 4 * f p + step pi t f x / 4 * g p +
          step pi t (fun q => f q * g q) x / 4)) := by
    funext p
    ring
  rw [e, step_linear pi (fun p => f p * g p), affine mass x t _ _ _ f g]
  ring

theorem theta_stars (mass : ∑ x, pi x = 1) (f g h : X → ℝ) (u t : ℝ) :
    theta pi f g h u t =
      (star pi f g h u t t + star pi f g h 1 (u * t) (u * t)) / 2 := by
  unfold theta star
  simp only [independent_switches mass, compose mass, step_one]
  have he := avg_linear pi
    (fun x => f x * step pi u (fun p => step pi t g p * step pi t h p) x)
    (fun x => f x * step pi (u * t) g x * step pi (u * t) h x) (1 / 2) (1 / 2)
  rw [reverse] at he
  have eq : (fun x => step pi u f x * (step pi t g x * step pi t h x)) =
      (fun x => step pi u f x * step pi t g x * step pi t h x) := by
    funext x
    ring
  rw [eq] at he
  have m (a b : ℝ) : (a + b) / 2 = 1 / 2 * a + 1 / 2 * b := by ring
  rw [m, ← he]
  congr 1
  funext x
  ring

theorem triangle_stars (mass : ∑ x, pi x = 1) (f g h : X → ℝ) (b v : ℝ) :
    triangle pi f g h b v =
      (star pi f g h v 1 b + star pi f g h v b 1) / 2 := by
  unfold triangle star
  simp only [step_one]
  have e (p : X) : (fun q => h q * ((step pi v f p + step pi v f q) / 2)) =
      (fun q => step pi v f p / 2 * h q + (1 / 2) * (step pi v f q * h q) + 0) := by
    funext q
    ring
  simp only [e, affine mass _ _ _ _ _ h (fun q => step pi v f q * h q)]
  have he := avg_linear pi (fun x => step pi v f x * g x * step pi b h x)
    (fun x => g x * step pi b (fun p => step pi v f p * h p) x) (1 / 2) (1 / 2)
  rw [reverse pi b g] at he
  have eq : (fun x => step pi b g x * (step pi v f x * h x)) =
      (fun x => step pi v f x * step pi b g x * h x) := by
    funext x
    ring
  rw [eq] at he
  have m (a b : ℝ) : (a + b) / 2 = 1 / 2 * a + 1 / 2 * b := by ring
  rw [m, ← he]
  congr 1
  funext x
  ring

end F81

end GTRQuarnets
