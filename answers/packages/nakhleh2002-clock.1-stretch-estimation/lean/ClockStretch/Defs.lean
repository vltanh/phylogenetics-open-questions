import Mathlib

open Filter
open scoped BigOperators

namespace ClockStretch

noncomputable def maxLogError {I : Type*} (x y : I → ℝ) : ℝ :=
  sSup (Set.range fun i => |x i - y i|)

noncomputable def logStretch {I : Type*} (accepted : Set (I → ℝ)) (x : I → ℝ) : ℝ :=
  sInf (Set.range fun y : accepted => maxLogError x y.1)

noncomputable def signalTolerance (g : ℝ → ℝ) (eps t : ℝ) : ℝ :=
  min (g (t * Real.exp eps) - g t) (g t - g (t * Real.exp (-eps)))

noncomputable def rateAt {m : ℕ} (first step : ℝ) (i : Fin m) : ℝ :=
  first + step * (i.val : ℝ)

noncomputable def moment {m : ℕ} (w : Fin m → ℝ)
    (first step t : ℝ) : ℝ :=
  ∑ i, w i * Real.exp (-(rateAt first step i) * t)

noncomputable def jcEntry (correlation : ℝ) (a b : Fin 4) : ℝ :=
  if a = b then (1 + 3 * correlation) / 4 else (1 - correlation) / 4

noncomputable def jcStarLaw {L : Type*} [Fintype L] {m : ℕ}
    (weights : Fin m → ℝ) (first step : ℝ) (pendants : L → ℝ)
    (observations : L → Fin 4) : ℝ :=
  ∑ i, weights i *
    (∑ root : Fin 4, (1 / 4 : ℝ) *
      (∏ x : L, jcEntry (Real.exp (-(rateAt first step i) * pendants x))
        root (observations x)))

end ClockStretch
