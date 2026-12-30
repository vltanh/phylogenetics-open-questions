module

public import RootBlobImage.PathDefs

@[expose] public section
noncomputable section
namespace RootBlobImage

/-- Conditional lengths after excluding the chosen incoming edge. -/
structure Branch (I : Type*) [Fintype I] where
  weight : I → ℝ
  length : I → ℕ
  positive : ∀ i, 0 < weight i
  total : ∑ i, weight i = 1
  live : ∀ i, 1 ≤ length i

def binaryMean {I J : Type*} [Fintype I] [Fintype J] (L : Branch I) (R : Branch J)
    (p t : ℝ) (a b : Channel) : Channel :=
  blend p (pathMixture L.weight L.length t a) (pathMixture R.weight R.length t b)

end RootBlobImage
