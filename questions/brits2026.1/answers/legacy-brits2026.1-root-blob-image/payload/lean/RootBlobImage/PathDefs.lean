import RootBlobImage.Defs

noncomputable section

namespace RootBlobImage

/-! Literal finite mixtures of two-terminal paths. Every path has one common
amplifier and `length i` further edges, all carrying the same JC channel. -/

def pathCoefficient {ι : Type*} [Fintype ι]
    (weight : ι → ℝ) (length : ι → ℕ) (t : ℝ) : ℝ :=
  Finset.univ.sum (fun i => weight i * t ^ length i)

def pathMixture {ι : Type*} [Fintype ι]
    (weight : ι → ℝ) (length : ι → ℕ) (t : ℝ) (b : Channel) : Channel :=
  ⟨Finset.univ.sum (fun i => weight i * (b.x * t ^ length i)),
   Finset.univ.sum (fun i => weight i * (b.y * t ^ length i)),
   Finset.univ.sum (fun i => weight i * (b.z * t ^ length i))⟩

def pathTime (a : Channel) (bound : ℕ) : ℝ :=
  1 - margin a / (2 * ((bound : ℝ) + 1))

def pathAmplifier {ι : Type*} [Fintype ι] (a : Channel)
    (weight : ι → ℝ) (length : ι → ℕ) (bound : ℕ) : Channel :=
  amplify a (pathCoefficient weight length (pathTime a bound))

end RootBlobImage
