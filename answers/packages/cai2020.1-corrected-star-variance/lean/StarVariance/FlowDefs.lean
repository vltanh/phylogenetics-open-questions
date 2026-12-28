module
public import StarVariance.TwoDemeDefs

@[expose] public noncomputable section
namespace StarVariance

abbrev Curve := ℝ → ℝ
abbrev ForestPair := List Shape × List Shape

def mixes (f : Fin 7 → Curve) (t : ℝ) :=
  ∑ k, (Nat.choose 6 k.val : ℝ)/64 * f k t

def spectral (c : Coeff) (t : ℝ) :=
  ∑ i, (c i : ℝ) * Real.exp (-(i.val:ℝ) * t)

def backward (q : ℝ) (b : ℝ) (u f : Curve) :=
  f 0 = b ∧ ∀ t, HasDerivAt f (u t - q*f t) t

/-- The first-step equations count each available merger once, including multiplicities. -/
def forestLaw : ℕ → List Shape → List Shape → Curve → Prop
  | 0, a, b, f => f = (fun _ => (eventual 6 (a++b) : ℝ))
  | k+1, a, b, f =>
    ∃ g : ForestPair → Curve,
      (∀ p ∈ demeNext a b, forestLaw k p.1 p.2 (g p)) ∧
      backward (demeRate a b) (eventual 6 (a++b))
        (fun t => ((demeNext a b).map (fun p => g p t)).sum) f

def isNetworkMass (v : Curve) :=
  ∃ f : Fin 7 → Curve, (∀ k, forestLaw 6 (demeInitial k.val) (demeInitial (6-k.val)) (f k)) ∧ v = mixes f

end StarVariance
