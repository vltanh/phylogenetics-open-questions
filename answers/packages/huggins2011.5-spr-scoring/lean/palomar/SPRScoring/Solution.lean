module
public import SPRScoring.Results
public section

namespace SPRScoringChallenge
open SPRScoring
open scoped BigOperators

theorem graftGeometry {P B : Type} [Fintype P] [Fintype B]
    (H : SimpleGraph P) (G : SimpleGraph B) (hH : H.IsTree) (hG : G.IsTree)
    (s : P) (u v : B) (he : G.Adj u v) (x y : P) (j k : B) :
    (graft H G s u v).dist (leftV x) (leftV y) = H.dist x y ∧
    (graft H G s u v).dist (rightV j) (rightV k) =
      G.dist j k + (if crosses G u v j k then 1 else 0) ∧
    (graft H G s u v).dist (leftV x) (rightV j) = H.dist x s + 1 + hdist G u v j :=
  SPRScoring.graftGeometry H G hH hG s u v he x y j k

theorem subdivisionCharge (W A d : ℝ) :
    W*(d+1)^2 - 2*A*(d+1) - (W*d^2 - 2*A*d) = W*(2*d+1)-2*A :=
  SPRScoring.subdivisionCharge W A d

theorem crossMoment {p : ℕ} (W h : ℝ) (a A : Fin p → ℝ) :
    (∑ x, (W*(a x+h)^2-2*A x*(a x+h))) =
    (∑ x, (W*(a x)^2-2*A x*a x)) + (p : ℝ)*W*h^2 +
    2*h*(∑ x, (W*a x-A x)) :=
  SPRScoring.crossMoment W h a A

theorem strictTrap :
    risk5 start5 = 32 ∧
    (∀ T : Cherries, valid5 T → (start5 ∩ T).card = 1 → risk5 T = 34) ∧
    risk5 neighbor5 = 26 :=
  SPRScoring.strictTrap

end SPRScoringChallenge
