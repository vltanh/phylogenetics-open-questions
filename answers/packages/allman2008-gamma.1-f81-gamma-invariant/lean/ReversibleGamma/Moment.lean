module

public import ReversibleGamma.Operators
public import ReversibleGamma.Gamma

@[expose] public noncomputable section

namespace ReversibleGamma

/-- The mixed fourth moment of an invariant and continuous gamma mixture,
with the same random rate on every edge of the quartet. -/
theorem fourth_moment {Ω I : Type*} [Fintype Ω] [Fintype I]
    (π : Ω → ℝ) (U : I → Ω → ℝ) (v : I → ℝ)
    (hu : Modes π U) (hv : ∀ i, 0 ≤ v i)
    (r : Rates) (g : Geometry) (i j k l : I) :
    average r (prune π U v g (U i) (U j) (U k) (U l)) =
      ∑ m, weight π (U i * U j) (U m) * weight π (U k * U l) (U m) *
        survival r.p r.shape (g.a*v i + g.b*v j + g.c*v k + g.d*v l + g.e*v m) := by
  sorry

end ReversibleGamma
