import QuadraticTBR.Defs

open scoped BigOperators
open QuadraticTBR

namespace QuadraticTBRChallenge

/-- Equations (1) and (2), decomposing the cross-component penalty. -/
theorem unary_and_coupled {I S L R : Type*} [DecidableEq I] [DecidableEq S]
    (all onlyLeft onlyRight coupled : Finset I) (w : I → ℕ)
    (lm : L → I → Finset S) (rm : R → I → Finset S)
    (left left0 : L) (right right0 : R)
    (hcomplete : onlyLeft ∪ onlyRight ∪ coupled = all)
    (hsplit : Disjoint onlyLeft onlyRight)
    (hcoupled : Disjoint (onlyLeft ∪ onlyRight) coupled)
    (hr : ∀ i ∈ onlyLeft, rm right i = rm right0 i)
    (hl : ∀ i ∈ onlyRight, lm left i = lm left0 i) :
    joinCost all w (lm left) (rm right) =
      joinCost onlyLeft w (lm left) (rm right0) +
      joinCost onlyRight w (lm left0) (rm right) +
      joinCost coupled w (lm left) (rm right) := by
  sorry

/-- Equation (2), minimum-unary representatives preserve the best pair. -/
theorem signature_representatives {I S L R : Type*} [DecidableEq S]
    (coupled : Finset I) (w : I → ℕ)
    (lm : L → I → Finset S) (rm : R → I → Finset S)
    (u : L → ℕ) (v : R → ℕ) (leftRep : L → L) (rightRep : R → R)
    (hleft : ∀ a i, i ∈ coupled → lm (leftRep a) i = lm a i)
    (hright : ∀ b i, i ∈ coupled → rm (rightRep b) i = rm b i)
    (hu : ∀ a, u (leftRep a) ≤ u a) (hv : ∀ b, v (rightRep b) ≤ v b) :
    ∀ a b, u (leftRep a) + v (rightRep b) +
        joinCost coupled w (lm (leftRep a)) (rm (rightRep b)) ≤
      u a + v b + joinCost coupled w (lm a) (rm b) := by
  sorry

/-- Equations (3) and (4), one separable transform stage. -/
theorem transform_step {I S : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] [DecidableEq S] (w : I → ℕ)
    (f : (I → Finset S) → WithTop ℕ) (J : Finset I)
    (j : I) (hj : j ∉ J) (target : I → Finset S) :
    coordinateTransform w j (partialTransform w f J) target =
      partialTransform w f (insert j J) target := by
  sorry

/-- Equation (5), intersecting masks and a subset minimum suffice for a slice. -/
theorem mask_transform {S : Type*} [Fintype S] [DecidableEq S]
    (w : ℕ) (target : Finset S) (f : Finset S → WithTop ℕ) :
    Finset.univ.inf
        (fun a : Finset S => f a + (disjointCost w a target : WithTop ℕ)) =
      min (target.inf (fun x => (Finset.univ.filter (fun a : Finset S => x ∈ a)).inf f))
        ((w : WithTop ℕ) + ((Finset.univ \ target).powerset.inf f)) := by
  sorry

/-- Theorem 2, the output of the augmented candidate set improves on the start. -/
theorem keeps_greedy {Tree : Type*} [DecidableEq Tree] (score : Tree → ℕ)
    (start output : Tree) (candidates : Finset Tree)
    (hstart : start ∈ candidates) (hmin : ∀ t ∈ candidates, score output ≤ score t) :
    score output ≤ score start := by
  sorry

/-- Seven-leaf example, weighted Fitch scores of the start and TBR winner. -/
theorem example_scores : sampleScore sampleStart = 189 ∧ sampleScore sampleBest = 172 := by
  sorry

/-- Proposition 3, the RF comparisons reverse when the two outputs are used as truth. -/
theorem no_pointwise_dominance {Tree : Type*} (dist : Tree → Tree → ℕ)
    (hzero : ∀ t, dist t t = 0) (hpos : ∀ a b, a ≠ b → 0 < dist a b)
    (a b : Tree) (hdiff : a ≠ b) :
    dist a a < dist b a ∧ dist b b < dist a b := by
  sorry

end QuadraticTBRChallenge
