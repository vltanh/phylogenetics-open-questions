module
public import DependentQuartets.HullAttainment
public import DependentQuartets.FiniteLaw
@[expose] public noncomputable section
namespace DependentQuartets
open scoped BigOperators

/-- The maximizing chord is realized by an explicit two-point finite probability law. -/
theorem hull_count_law (B : Block) (f : ℕ → ℝ) :
    ∃ P : Law (Fin (B.b+1)), (∑ d : Fin (B.b+1), P.mass d*(d.val:ℝ)) = B.b*B.q ∧
      (∑ d : Fin (B.b+1), P.mass d*f d) = hull B f := by
  obtain ⟨a,c,hac,hc,θ,hθ,mean,value⟩ := hull_attained B f
  let A : Fin (B.b+1) := ⟨a,by omega⟩
  let C : Fin (B.b+1) := ⟨c,by omega⟩
  let P := Law.mix θ hθ (Law.point A) (Law.point C)
  refine ⟨P,?_,?_⟩
  · dsimp only [P]
    rw [Law.sum_mix]
    simpa [Law.point,A,C] using mean
  · dsimp only [P]
    rw [Law.sum_mix]
    simpa [Law.point,A,C] using value.symm

end DependentQuartets
