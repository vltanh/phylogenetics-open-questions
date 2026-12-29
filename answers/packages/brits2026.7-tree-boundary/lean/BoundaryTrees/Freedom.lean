module

public import BoundaryTrees.Channels

set_option autoImplicit false

@[expose] public section

namespace BoundaryTrees
noncomputable section

def splitPair (m : Model) (continuous : Bool) (r a b : Spectrum) : Prop :=
  allowed m continuous a ∧ allowed m continuous b ∧ ∀ h, a h = r h * b h

def greatestPair (m : Model) (continuous : Bool) (r a b : Spectrum) : Prop :=
  splitPair m continuous r a b ∧
  ∀ u v, splitPair m continuous r u v → ∀ h, u h ≤ a h ∧ v h ≤ b h

def volume (a : Spectrum) : ℝ := a (1,0) * a (0,1) * a (1,1)

def rateFactor (a : Spectrum) : Spectrum :=
  fun h => if h = 0 then 1 else volume a / a h ^ 2

def fromFactors (t : Spectrum) : Spectrum :=
  fun h => if h = 0 then 1 else Real.sqrt (volume t / t h)

def cap (a : Spectrum) : Spectrum := fun h => min 1 (a h)

def peak (r : Spectrum) := fromFactors (cap (rateFactor r))

def kimuraTop (r : Spectrum) : Spectrum :=
  let p := r (1,0)
  let q := r (0,1)
  let y := min 1 q⁻¹
  let x := min ((1+y)/2) ((1+q*y)/(2*p))
  fun h => if h = 0 then 1 else if h = (0,1) then y else x

end
end BoundaryTrees
