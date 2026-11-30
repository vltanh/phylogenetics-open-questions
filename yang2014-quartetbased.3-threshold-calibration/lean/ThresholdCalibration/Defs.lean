import Mathlib

/-! Definitions of the literal four-taxon Yang et al. (2014) filter.
    The stochastic model is the full four-state JC site law on 12|34. -/
namespace ThresholdCalibration

abbrev State := Fin 4
abbrev SiteLaw := State → State → State → State → ℝ

noncomputable def quartet12 (D : SiteLaw) : ℝ :=
  ∑ a : State, ∑ b : State, if a = b then 0 else D a a b b

noncomputable def quartet13 (D : SiteLaw) : ℝ :=
  ∑ a : State, ∑ b : State, if a = b then 0 else D a b a b

noncomputable def quartet14 (D : SiteLaw) : ℝ :=
  ∑ a : State, ∑ b : State, if a = b then 0 else D a b b a

/-- The triplet 1|23, with taxon 4 marginalized. -/
noncomputable def triplet (D : SiteLaw) : ℝ :=
  ∑ a : State, ∑ b : State, ∑ c : State, if a = b then 0 else D a b b c

/-- The event remaining after subtracting 14|23 from 1|23. -/
noncomputable def residual (D : SiteLaw) : ℝ :=
  ∑ a : State, ∑ b : State, ∑ c : State,
    if a = b ∨ a = c then 0 else D a b b c

noncomputable def pendant (D : SiteLaw) : ℝ :=
  min (residual D)
    (min (residual (fun a b c d => D a b d c))
      (residual (fun a b c d => D a d b c)))

noncomputable def pendantMean (D : SiteLaw) : ℝ :=
  (pendant D + pendant (fun a b c d => D b a c d) +
    pendant (fun a b c d => D b c a d) + pendant (fun a b c d => D b c d a)) / 4

def FilterSuccess (T F G m c : ℝ) : Prop :=
  c * m / 100 ≤ T ∧ F < c * m / 100 ∧ G < c * m / 100

def RobustSuccess (T F m δ s : ℝ) : Prop :=
  ∀ T' F' m' : ℝ, |T' - T| ≤ δ → |F' - F| ≤ δ → |m' - m| ≤ δ →
    F' < s * m' ∧ s * m' ≤ T'

noncomputable def optimalScale (T F m : ℝ) : ℝ := (T + F) / (2 * m)
noncomputable def radius (T F m : ℝ) : ℝ := m * (T - F) / (2 * m + T + F)

noncomputable def kernel (x : ℝ) (a b : State) : ℝ :=
  if a = b then (1 + 3 * x) / 4 else (1 - x) / 4

noncomputable def jcLaw (x1 x2 x3 x4 t : ℝ) : SiteLaw := fun a b c d =>
  (∑ u : State, ∑ v : State,
    kernel t u v * kernel x1 u a * kernel x2 u b * kernel x3 v c * kernel x4 v d) / 4

noncomputable def prod4 (a b c d : ℝ) : ℝ := a * b * c * d
noncomputable def tripleSum (a b c d : ℝ) : ℝ := a*b*c + a*b*d + a*c*d + b*c*d
noncomputable def pairA (a b c d : ℝ) : ℝ := a*b + c*d
noncomputable def pairB (a b c d : ℝ) : ℝ := a*c + b*d
noncomputable def pairC (a b c d : ℝ) : ℝ := a*d + b*c

noncomputable def p12 (a b c d t : ℝ) : ℝ := (3 / 64 : ℝ) *
  (1 + 3 * pairA a b c d + 9 * prod4 a b c d -
    t * (4 * prod4 a b c d + 2 * tripleSum a b c d + pairB a b c d + pairC a b c d))
noncomputable def p13 (a b c d t : ℝ) : ℝ := (3 / 64 : ℝ) *
  (1 - pairA a b c d + prod4 a b c d +
    t * (4 * prod4 a b c d - 2 * tripleSum a b c d + 3 * pairB a b c d - pairC a b c d))
noncomputable def p14 (a b c d t : ℝ) : ℝ := (3 / 64 : ℝ) *
  (1 - pairA a b c d + prod4 a b c d +
    t * (4 * prod4 a b c d - 2 * tripleSum a b c d + 3 * pairC a b c d - pairB a b c d))

noncomputable def triplePoly (a b c : ℝ) : ℝ :=
  (3 / 16 : ℝ) * (1 + 3*b*c - a*b - a*c - 2*a*b*c)

noncomputable def abc (a b c d : ℝ) : ℝ × ℝ × ℝ :=
  (pairA a b c d + 2 * prod4 a b c d,
    pairB a b c d + 2 * prod4 a b c d,
    pairC a b c d + 2 * prod4 a b c d)

end ThresholdCalibration
