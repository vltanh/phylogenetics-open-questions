module

public import RootBlobImage.ResponseDefs
public import RootBlobImage.ContinuousDefs

@[expose] public section
noncomputable section
namespace RootBlobImage

def k2Legal {E : Type*} (c : Assignment E) : Prop :=
  legal .K2P c ∧ RateCompatible c.left ∧ RateCompatible c.right ∧
    ∀ e, RateCompatible (c.internal e)

def lengthSum {E : Type*} (d : E → ℝ) (p : List E) : ℝ :=
  (p.map d).sum

/-- The two crossing edges are counted on every path. -/
def levelLengths {I E : Type*} [Fintype I] (R : RouteData I E) : Prop :=
  ∃ l r : ℝ, ∃ d : E → ℝ, 0 < l ∧ 0 < r ∧ (∀ e, 0 < d e) ∧
    ∀ i, l + (lengthSum d (R.path i) + r) = 1

def face (t : ℝ) : Channel := ⟨t,t^2,t⟩

end RootBlobImage
