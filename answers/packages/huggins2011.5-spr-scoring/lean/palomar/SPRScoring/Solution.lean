module
public import SPRScoring.Results
public section

namespace SPRScoringChallenge
open SPRScoring Finset
open scoped Classical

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

theorem increment (W A d x : ℝ) :
    charge W A (d+x) - charge W A d = 2*(W*d-A)*x + W*x^2 :=
  SPRScoring.increment W A d x

theorem singleCross {p b : ℕ} (W : ℝ) (A d : Fin p → Fin b → ℝ) (x : Fin b → ℝ) :
    (∑ j, ∑ i, (charge W (A i j) (d i j+x j) - charge W (A i j) (d i j))) =
      (∑ j, (∑ i, 2*(W*d i j - A i j))*x j) + W*p*(∑ j, (x j)^2) :=
  SPRScoring.singleCross W A d x

theorem residualCharge (W l z r lr zp zc zr : ℝ) :
    (zc-zp-zr + W*(l-z)*z) + (-(lr-zr) + W*(l-z)*r) =
    zc - zp - lr + W*(l-z)*(z+r) :=
  SPRScoring.residualCharge W l z r lr zp zc zr

theorem heightStep {b : ℕ} (k : ℝ) (d g u v : Fin b → ℝ)
    (h : ∀ j, movesInto k (d j) (u j) (v j)) :
    let y := fun j => d j + 1 - u j - v j
    (∑ j, y j) = (∑ j, d j) + b - ((∑ j, u j) + ∑ j, v j) ∧
    (∑ j, g j*y j) = (∑ j, g j*d j) + (∑ j, g j) -
      (∑ j, g j*u j) - (∑ j, g j*v j) ∧
    (∑ j, (y j)^2) = (∑ j, (d j)^2) + 2*(∑ j, d j) +
      2*(k-1)*((∑ j, u j) + ∑ j, v j) + b - (∑ j, u j) + (∑ j, v j) :=
  SPRScoring.heightStep k d g u v h

theorem coupleCross {p b : ℕ} (W : ℝ) (A d : Fin p → Fin b → ℝ)
    (x : Fin p → ℝ) (y : Fin b → ℝ) :
    (∑ i, ∑ j, charge W (A i j) (d i j+x i+y j)) =
    (∑ i, ∑ j, charge W (A i j) (d i j+x i)) +
    (∑ i, ∑ j, charge W (A i j) (d i j+y j)) -
    (∑ i, ∑ j, charge W (A i j) (d i j)) + 2*W*(∑ i, x i)*(∑ j, y j) :=
  SPRScoring.coupleCross W A d x y

theorem combine (W x u base p q : ℝ) :
    atPoint (2*W*u,p) x + q - base = p+q-base+2*W*x*u :=
  SPRScoring.combine W x u base p q

theorem discard (a b c : Line) (x : ℝ) (h : b.1 < a.1) (k : c.1 < b.1)
    (bad : ¬ turn a b c) : atPoint a x < atPoint b x ∨ atPoint c x ≤ atPoint b x :=
  SPRScoring.discard a b c x h k bad

theorem advance (a b : Line) (x y : ℝ) (h : b.1 < a.1) (xy : x ≤ y)
    (p : atPoint b x ≤ atPoint a x) : atPoint b y ≤ atPoint a y :=
  SPRScoring.advance a b x y h xy p

theorem front (a b : Line) (l : List Line) (x : ℝ) (e : envelope (a :: b :: l))
    (p : atPoint a x < atPoint b x) : ∀ c ∈ b :: l, atPoint a x < atPoint c x :=
  SPRScoring.front a b l x e p

theorem strictTrap :
    risk5 start5 = 32 ∧
    (∀ T : Cherries, valid5 T → (start5 ∩ T).card = 1 → risk5 T = 34) ∧
    risk5 neighbor5 = 26 :=
  SPRScoring.strictTrap

theorem values5 (w : ℝ) :
    loss5 w start5 = 16*w ∧ loss5 w neighbor5 = 14+6*w ∧ loss5 w target5 = 16 :=
  SPRScoring.values5 w

theorem weightedTrap (w : ℝ) (hw : 1 < w) (T : Cherries) (v : valid5 T) :
    (T ≠ target5 → loss5 w target5 < loss5 w T) ∧
    ((start5 ∩ T).card = 1 → (loss5 w start5 < loss5 w T ↔ w < 3)) ∧
    (T ≠ target5 → T ≠ start5 → loss5 w neighbor5 ≤ loss5 w T) ∧
    (loss5 w neighbor5 < loss5 w start5 ↔ 7 < 5*w) :=
  SPRScoring.weightedTrap w hw T v

theorem escape (w : ℝ) (h : 1 < w) :
    adjacent5 start5 neighbor5 ∧ (neighbor5 ∩ target5).card = 1 ∧
    ¬adjacent5 start5 target5 ∧
    (∀ t, valid5 t → adjacent5 start5 t → loss5 w neighbor5 ≤ loss5 w t) ∧
    (loss5 w neighbor5 < loss5 w start5 ↔ 7 < 5*w) :=
  SPRScoring.escape w h

theorem threshold (a b u v : Branch) (n : leaves a + leaves b ≤ 7)
    (e : u ∈ alternatives a) (f : v ∈ alternatives b)
    (W base l r : ℝ) (hl : base ≤ l) (hr : base ≤ r) :
    base ≤ l + r - base + 2*W*shift a u*shift b v :=
  SPRScoring.threshold a b u v n e f W base l r hl hr

theorem mapBarrier :
    loss8 home8 = 107 ∧ (∀ t ∈ regrafts home8, 108 ≤ loss8 t) ∧
    aim8.1 ∈ alternatives home8.1 ∧ aim8.2 ∈ alternatives home8.2 ∧
    loss8 (aim8.1,home8.2) = 112 ∧ loss8 (home8.1,aim8.2) = 108 ∧ loss8 aim8 = 103 :=
  SPRScoring.mapBarrier

end SPRScoringChallenge
