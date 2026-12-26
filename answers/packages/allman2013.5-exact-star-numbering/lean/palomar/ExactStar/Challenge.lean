module

public import Mathlib

@[expose] public section
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace ExactStar

open scoped BigOperators

inductive RawTree where
  | leaf : Fin 4 → RawTree
  | fork : RawTree → RawTree → RawTree
  deriving DecidableEq, Repr

def taxa : RawTree → Finset (Fin 4)
  | .leaf a => {a}
  | .fork l r => taxa l ∪ taxa r

/-- Root depth of the MRCA, evaluated only on distinct leaves in the tree. -/
def mrcaDepth : RawTree → Fin 4 → Fin 4 → ℕ
  | .leaf _, _, _ => 0
  | .fork l r, a, b =>
      if a ∈ taxa l ∧ b ∈ taxa l then 1 + mrcaDepth l a b
      else if a ∈ taxa r ∧ b ∈ taxa r then 1 + mrcaDepth r a b else 0

/-- Twelve caterpillars followed by the three balanced rooted quartet topologies. -/
def quartet : Fin 15 → RawTree :=
  ![(.fork (.fork (.fork (.leaf 0) (.leaf 1)) (.leaf 2)) (.leaf 3)),
    (.fork (.fork (.fork (.leaf 0) (.leaf 1)) (.leaf 3)) (.leaf 2)),
    (.fork (.fork (.fork (.leaf 0) (.leaf 2)) (.leaf 1)) (.leaf 3)),
    (.fork (.fork (.fork (.leaf 0) (.leaf 2)) (.leaf 3)) (.leaf 1)),
    (.fork (.fork (.fork (.leaf 0) (.leaf 3)) (.leaf 1)) (.leaf 2)),
    (.fork (.fork (.fork (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1)),
    (.fork (.fork (.fork (.leaf 1) (.leaf 2)) (.leaf 0)) (.leaf 3)),
    (.fork (.fork (.fork (.leaf 1) (.leaf 2)) (.leaf 3)) (.leaf 0)),
    (.fork (.fork (.fork (.leaf 1) (.leaf 3)) (.leaf 0)) (.leaf 2)),
    (.fork (.fork (.fork (.leaf 1) (.leaf 3)) (.leaf 2)) (.leaf 0)),
    (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.leaf 0)) (.leaf 1)),
    (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.leaf 1)) (.leaf 0)),
    (.fork (.fork (.leaf 0) (.leaf 1)) (.fork (.leaf 2) (.leaf 3))),
    (.fork (.fork (.leaf 0) (.leaf 2)) (.fork (.leaf 1) (.leaf 3))),
    (.fork (.fork (.leaf 0) (.leaf 3)) (.fork (.leaf 1) (.leaf 2)))]

def leafPair : Fin 6 → Fin 4 × Fin 4 :=
  ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- Half the STAR distance with normalized node numbers `(1,a,0)`. -/
noncomputable def rankDistance (a : ℝ) (t : Fin 15) (p : Fin 6) : ℝ :=
  match mrcaDepth (quartet t) (leafPair p).1 (leafPair p).2 with
  | 0 => 1
  | 1 => a
  | _ => 0

/-- Uniform choice among all minimum entries; zero for a non-minimum. -/
noncomputable def minimumMass {n : ℕ} (d : Fin n → ℝ) (i : Fin n) : ℝ :=
  if ∀ j, d i ≤ d j then (∑ j, if d j = d i then (1 : ℝ) else 0)⁻¹ else 0

/-- The only route to `(((0,1),2),3)` first merges 01, then 01 with 2.
The three second-stage distances have all been multiplied by 2. -/
noncomputable def caterpillarMass (d : Fin 6 → ℝ) : ℝ :=
  minimumMass d 0 * minimumMass ![d 1 + d 3, d 2 + d 4, 2 * d 5] 0

/-- The two routes to `((0,1),(2,3))`, distinguished by the first cherry. -/
noncomputable def balancedMass (d : Fin 6 → ℝ) : ℝ :=
  minimumMass d 0 * minimumMass ![d 1 + d 3, d 2 + d 4, 2 * d 5] 2 +
  minimumMass d 5 * minimumMass ![d 1 + d 2, d 3 + d 4, 2 * d 0] 2

/-- Multiplication of all distances by the same positive constant is omitted. -/
noncomputable def profileTwo (a : ℝ) (i j : Fin 15) (p : Fin 6) : ℝ :=
  rankDistance a i p + rankDistance a j p

/-- The two internal branch noncoalescence parameters are `x,y`. -/
noncomputable def caterpillarLaw (x y : ℝ) : Fin 15 → ℝ :=
  ![(1 / 18) * x * y^3 + (1 / 3) * x * y + (-2 / 3) * x + (-2 / 3) * y + 1,
    (-1 / 9) * x * y^3 + (-1 / 6) * x * y + (1 / 3) * y,
    (1 / 18) * x * y^3 + (-1 / 3) * x * y + (1 / 3) * x,
    (-1 / 9) * x * y^3 + (1 / 6) * x * y,
    (1 / 18) * x * y^3,
    (1 / 18) * x * y^3,
    (1 / 18) * x * y^3 + (-1 / 3) * x * y + (1 / 3) * x,
    (-1 / 9) * x * y^3 + (1 / 6) * x * y,
    (1 / 18) * x * y^3,
    (1 / 18) * x * y^3,
    (1 / 18) * x * y^3,
    (1 / 18) * x * y^3,
    (-1 / 18) * x * y^3 + (-1 / 6) * x * y + (1 / 3) * y,
    (-1 / 18) * x * y^3 + (1 / 6) * x * y,
    (-1 / 18) * x * y^3 + (1 / 6) * x * y]

noncomputable def balancedLaw (x y : ℝ) : Fin 15 → ℝ :=
  ![(-5 / 18) * x * y + (1 / 3) * y,
    (-5 / 18) * x * y + (1 / 3) * y,
    (1 / 18) * x * y,
    (1 / 18) * x * y,
    (1 / 18) * x * y,
    (1 / 18) * x * y,
    (1 / 18) * x * y,
    (1 / 18) * x * y,
    (1 / 18) * x * y,
    (1 / 18) * x * y,
    (-5 / 18) * x * y + (1 / 3) * x,
    (-5 / 18) * x * y + (1 / 3) * x,
    (4 / 9) * x * y + (-2 / 3) * x + (-2 / 3) * y + 1,
    (1 / 9) * x * y,
    (1 / 9) * x * y]

/-- Exact success probability from two iid gene trees with the supplied law. -/
noncomputable def accuracyC (p : Fin 15 → ℝ) (a : ℝ) : ℝ :=
  ∑ i, ∑ j, p i * p j * caterpillarMass (profileTwo a i j)

noncomputable def accuracyB (p : Fin 15 → ℝ) (a : ℝ) : ℝ :=
  ∑ i, ∑ j, p i * p j * balancedMass (profileTwo a i j)

noncomputable def mixedC (p : Fin 15 → ℝ) (w : ℝ) : ℝ :=
  w * accuracyC p (1/4) + (1-w) * accuracyC p (3/4)

noncomputable def mixedB (p : Fin 15 → ℝ) (w : ℝ) : ℝ :=
  w * accuracyB p (1/4) + (1-w) * accuracyB p (3/4)

/-- Seven cells, retaining endpoint and tie behavior explicitly. -/
def InCell (r : Fin 7) (a : ℝ) : Prop :=
  ![a = 0, 0 < a ∧ a < 1/2, a = 1/2, 1/2 < a ∧ a < 2/3,
    a = 2/3, 2/3 < a ∧ a < 1, a = 1] r

/-- The computed success polynomials, certified against literal UPGMA in `Finite`. -/
noncomputable def riskC (r : Fin 7) (x y : ℝ) : ℝ :=
  ![(-2 / 27) * x^2 * y^4 + (4 / 27) * x^2 * y^2 + (2 / 27) * x * y^4 + (1 / 18) * x * y^3 + (4 / 27) * x * y^2 + (-5 / 9) * x * y + (-8 / 27) * y^2 + (2 / 9) * y + (1 / 3),
    (-2 / 81) * x^2 * y^6 + (1 / 27) * x^2 * y^4 + (-4 / 27) * x^2 * y^3 + (2 / 9) * x^2 * y^2 + (4 / 27) * x * y^4 + (1 / 18) * x * y^3 + (-4 / 9) * x * y^2 + (5 / 9) * x * y + (-2 / 3) * x + (-2 / 3) * y + 1,
    (-7 / 243) * x^2 * y^6 + (2 / 27) * x^2 * y^4 + (-11 / 81) * x^2 * y^3 + (2 / 9) * x^2 * y^2 + (-1 / 9) * x^2 * y + (11 / 81) * x * y^4 + (1 / 54) * x * y^3 + (-4 / 9) * x * y^2 + (2 / 3) * x * y + (-2 / 3) * x + (-2 / 3) * y + 1,
    (-5 / 162) * x^2 * y^6 + (2 / 27) * x^2 * y^4 + (-2 / 27) * x^2 * y^3 + (2 / 9) * x^2 * y^2 + (-2 / 9) * x^2 * y + (4 / 27) * x * y^4 + (-1 / 18) * x * y^3 + (-4 / 9) * x * y^2 + (7 / 9) * x * y + (-2 / 3) * x + (-2 / 3) * y + 1,
    (-7 / 324) * x^2 * y^6 + (1 / 18) * x^2 * y^4 + (-1 / 27) * x^2 * y^3 + (7 / 36) * x^2 * y^2 + (-2 / 9) * x^2 * y + (4 / 27) * x * y^4 + (-1 / 9) * x * y^3 + (-7 / 18) * x * y^2 + (7 / 9) * x * y + (-2 / 3) * x + (-2 / 3) * y + 1,
    (-1 / 81) * x^2 * y^6 + (1 / 27) * x^2 * y^4 + (1 / 6) * x^2 * y^2 + (-2 / 9) * x^2 * y + (4 / 27) * x * y^4 + (-1 / 6) * x * y^3 + (-1 / 3) * x * y^2 + (7 / 9) * x * y + (-2 / 3) * x + (-2 / 3) * y + 1,
    (29 / 1944) * x^2 * y^6 + (-11 / 324) * x^2 * y^4 + (11 / 81) * x^2 * y^3 + (-17 / 648) * x^2 * y^2 + (5 / 27) * x^2 * y + (-8 / 27) * x^2 + (11 / 162) * x * y^4 + (-7 / 27) * x * y^3 + (13 / 162) * x * y^2 + (-1 / 3) * x * y + (2 / 9) * x + (-5 / 162) * y^2 + (1 / 3)] r

noncomputable def riskB (r : Fin 7) (x y : ℝ) : ℝ :=
  ![(4 / 9) * x * y + (-2 / 3) * x + (-2 / 3) * y + 1,
    (-16 / 81) * x^2 * y^2 + (8 / 27) * x^2 * y + (8 / 27) * x * y^2 + (-2 / 3) * x + (-2 / 3) * y + 1,
    (52 / 243) * x^2 * y^2 + (-16 / 81) * x^2 * y + (-16 / 81) * x * y^2 + (16 / 27) * x * y + (-2 / 3) * x + (-2 / 3) * y + 1,
    (34 / 81) * x^2 * y^2 + (-4 / 9) * x^2 * y + (-4 / 9) * x * y^2 + (8 / 9) * x * y + (-2 / 3) * x + (-2 / 3) * y + 1,
    (34 / 81) * x^2 * y^2 + (-4 / 9) * x^2 * y + (-4 / 9) * x * y^2 + (8 / 9) * x * y + (-2 / 3) * x + (-2 / 3) * y + 1,
    (34 / 81) * x^2 * y^2 + (-4 / 9) * x^2 * y + (-4 / 9) * x * y^2 + (8 / 9) * x * y + (-2 / 3) * x + (-2 / 3) * y + 1,
    (92 / 243) * x^2 * y^2 + (-8 / 27) * x^2 * y + (-8 / 81) * x^2 + (-8 / 27) * x * y^2 + (-16 / 81) * x * y + (8 / 27) * x + (-8 / 81) * y^2 + (8 / 27) * y + (1 / 9)] r

def catBoundary (x y : ℝ) : ℝ :=
  36 + 18*y - 36*y^2 - x*(36 + 9*y - 24*y^2 - 2*y^5)

def balBoundary (x y : ℝ) : ℝ := 17*x*y - 18*x - 18*y + 18

def catGain (x y : ℝ) : ℝ :=
  x*y/81 * ((1-x)*(y^3-3*y^2+3) + y*(1-y)*(6-x*(y^3+y^2-y+3)))

/-- Rational version of the same finite UPGMA experiment for exact counterexamples. -/
def minimumMassQ {n : ℕ} (d : Fin n → ℚ) (i : Fin n) : ℚ :=
  if ∀ j, d i ≤ d j then (∑ j, if d j = d i then (1 : ℚ) else 0)⁻¹ else 0

def rankDistanceQ (a : ℚ) (t : Fin 15) (p : Fin 6) : ℚ :=
  match mrcaDepth (quartet t) (leafPair p).1 (leafPair p).2 with
  | 0 => 1
  | 1 => a
  | _ => 0

def balancedMassQ (d : Fin 6 → ℚ) : ℚ :=
  minimumMassQ d 0 * minimumMassQ ![d 1 + d 3, d 2 + d 4, 2 * d 5] 2 +
  minimumMassQ d 5 * minimumMassQ ![d 1 + d 2, d 3 + d 4, 2 * d 0] 2

/-- Balanced MSC law at x=y=1/2, in canonical quartet order. -/
def halfBalancedLawQ : Fin 15 → ℚ :=
  ![7/72, 7/72, 1/72, 1/72, 1/72, 1/72, 1/72, 1/72, 1/72, 1/72,
    7/72, 7/72, 4/9, 1/36, 1/36]

def balancedThreeQ (a : ℚ) : ℚ :=
  ∑ i, ∑ j, ∑ k, halfBalancedLawQ i * halfBalancedLawQ j * halfBalancedLawQ k *
    balancedMassQ (fun p => rankDistanceQ a i p + rankDistanceQ a j p + rankDistanceQ a k p)

/-- Relabelling acts on actual leaves, retaining the rooted hierarchy. -/
def relabel (e : Equiv.Perm (Fin 4)) : RawTree → RawTree
  | .leaf a => .leaf (e a)
  | .fork l r => .fork (relabel e l) (relabel e r)

noncomputable def rankDistanceRelabel (e : Equiv.Perm (Fin 4))
    (a : ℝ) (t : Fin 15) (p : Fin 6) : ℝ :=
  match mrcaDepth (relabel e (quartet t)) (e (leafPair p).1) (e (leafPair p).2) with
  | 0 => 1
  | 1 => a
  | _ => 0

noncomputable def accuracyCRelabel (e : Equiv.Perm (Fin 4))
    (p : Fin 15 → ℝ) (a : ℝ) : ℝ :=
  ∑ i, ∑ j, p i * p j * caterpillarMass
    (fun q => rankDistanceRelabel e a i q + rankDistanceRelabel e a j q)

noncomputable def accuracyBRelabel (e : Equiv.Perm (Fin 4))
    (p : Fin 15 → ℝ) (a : ℝ) : ℝ :=
  ∑ i, ∑ j, p i * p j * balancedMass
    (fun q => rankDistanceRelabel e a i q + rankDistanceRelabel e a j q)

/-- Full clade sets make child order irrelevant in ancestral merger histories. -/
def allClades : RawTree → Finset (Finset (Fin 4))
  | .leaf a => {{a}}
  | .fork l r => insert (taxa l ∪ taxa r) (allClades l ∪ allClades r)

def mergerPairs (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap (fun i =>
    ((List.range n).filter (fun j => i < j)).map (fun j => (i,j)))

def mergeForest (f : List RawTree) (i j : ℕ) : List RawTree :=
  .fork (f[i]?.getD (.leaf 0)) (f[j]?.getD (.leaf 0)) ::
    (((List.range f.length).filter (fun k => k ≠ i ∧ k ≠ j)).map
      (fun k => f[k]?.getD (.leaf 0)))

/-- Three ancestral binary merges suffice for every forest used below. -/
def rootKernel : ℕ → List RawTree → Fin 15 → ℚ
  | 0, f, t => if f.length = 1 ∧ allClades (f[0]?.getD (.leaf 0)) = allClades (quartet t)
      then 1 else 0
  | k+1, f, t => if f.length ≤ 1 then rootKernel 0 f t else
      ((mergerPairs f.length).map (fun ij => rootKernel k (mergeForest f ij.1 ij.2) t)).sum /
        (mergerPairs f.length).length

/-- Explicit finite branch events: 0/1 early 01 merger, then zero/one/two ABC mergers. -/
def caterpillarForest : Fin 9 → List RawTree :=
  ![[.fork (.fork (.leaf 0) (.leaf 1)) (.leaf 2), .leaf 3],
    [.fork (.leaf 0) (.leaf 1), .leaf 2, .leaf 3],
    [.leaf 0, .leaf 1, .leaf 2, .leaf 3],
    [.fork (.leaf 0) (.leaf 1), .leaf 2, .leaf 3],
    [.fork (.leaf 0) (.leaf 2), .leaf 1, .leaf 3],
    [.fork (.leaf 1) (.leaf 2), .leaf 0, .leaf 3],
    [.fork (.fork (.leaf 0) (.leaf 1)) (.leaf 2), .leaf 3],
    [.fork (.fork (.leaf 0) (.leaf 2)) (.leaf 1), .leaf 3],
    [.fork (.fork (.leaf 1) (.leaf 2)) (.leaf 0), .leaf 3]]

noncomputable def caterpillarEvent (x y : ℝ) : Fin 9 → ℝ :=
  ![(1-x)*(1-y), (1-x)*y, x*y^3,
    x*(y-y^3)/2, x*(y-y^3)/2, x*(y-y^3)/2,
    x*(2-3*y+y^3)/6, x*(2-3*y+y^3)/6, x*(2-3*y+y^3)/6]

def balancedForest : Fin 4 → List RawTree :=
  ![[.fork (.leaf 0) (.leaf 1), .fork (.leaf 2) (.leaf 3)],
    [.fork (.leaf 0) (.leaf 1), .leaf 2, .leaf 3],
    [.leaf 0, .leaf 1, .fork (.leaf 2) (.leaf 3)],
    [.leaf 0, .leaf 1, .leaf 2, .leaf 3]]

noncomputable def balancedEvent (x y : ℝ) : Fin 4 → ℝ :=
  ![(1-x)*(1-y), (1-x)*y, x*(1-y), x*y]

end ExactStar
-- END SHARED DEFINITIONS

namespace ExactStarChallenge
open ExactStar
open scoped BigOperators

/-- Section 3, finite MSC event construction. -/
theorem caterpillar_law_events (x y : ℝ) (t : Fin 15) :
    caterpillarLaw x y t = ∑ e, caterpillarEvent x y e *
      (rootKernel 3 (caterpillarForest e) t : ℝ) := by
  sorry

/-- Section 3, finite MSC event construction. -/
theorem balanced_law_events (x y : ℝ) (t : Fin 15) :
    balancedLaw x y t = ∑ e, balancedEvent x y e *
      (rootKernel 3 (balancedForest e) t : ℝ) := by
  sorry

/-- Section 3, event-law nonnegativity. -/
theorem laws_nonnegative (x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (∀ t, 0 ≤ caterpillarLaw x y t) ∧ (∀ t, 0 ≤ balancedLaw x y t) := by
  sorry

/-- Section 3, probability normalization. -/
theorem laws_normalized (x y : ℝ) :
    (∑ t, caterpillarLaw x y t) = 1 ∧ (∑ t, balancedLaw x y t) = 1 := by
  sorry

/-- Sections 2-4, arbitrary taxon relabelling. -/
theorem accuracy_relabel (e : Equiv.Perm (Fin 4)) (p : Fin 15 → ℝ) (a : ℝ) :
    accuracyCRelabel e p a = accuracyC p a ∧ accuracyBRelabel e p a = accuracyB p a := by
  sorry

/-- Theorem 4, exact law for the three-locus witness. -/
theorem half_balanced_cast (t : Fin 15) :
    (halfBalancedLawQ t : ℝ) = balancedLaw (1/2) (1/2) t := by
  sorry

/-- Theorem 2, profilewise numbering cells. -/
theorem profile_cell_equality (r : Fin 7) (a b : ℝ) (i j : Fin 15)
    (ha : InCell r a) (hb : InCell r b) :
    caterpillarMass (profileTwo a i j) = caterpillarMass (profileTwo b i j) ∧
      balancedMass (profileTwo a i j) = balancedMass (profileTwo b i j) := by
  sorry

/-- Theorem 2, exact caterpillar success polynomials. -/
theorem accuracyC_eq (r : Fin 7) (a x y : ℝ) (ha : InCell r a) :
    accuracyC (caterpillarLaw x y) a = riskC r x y := by
  sorry

/-- Theorem 2, exact balanced success polynomials. -/
theorem accuracyB_eq (r : Fin 7) (a x y : ℝ) (ha : InCell r a) :
    accuracyB (balancedLaw x y) a = riskB r x y := by
  sorry

/-- Theorem 1(1), arbitrary-profile balanced equality. -/
theorem balanced_profile_equality (i j : Fin 15) :
    (1/3 : ℝ)*balancedMass (profileTwo (1/4) i j) +
      (2/3 : ℝ)*balancedMass (profileTwo (3/4) i j) =
        balancedMass (profileTwo (1/2) i j) := by
  sorry

/-- Equation (2), eight-term iid caterpillar certificate. -/
theorem arbitrary_law_gain (p : Fin 15 → ℝ) :
    mixedC p (1/3)-accuracyC p (1/2) =
      (-2*p 0*p 5-2*p 0*p 9+p 0*p 13+p 0*p 14+2*p 1*p 3+2*p 1*p 7-
        p 2*p 12-p 6*p 12)/3 := by
  sorry

/-- Theorem 1, exact MSC gain. -/
theorem mixture_caterpillar_gap (x y : ℝ) :
    mixedC (caterpillarLaw x y) (1/3) - accuracyC (caterpillarLaw x y) (1/2) = catGain x y := by
  sorry

/-- Theorem 1 proof, complete balanced mixture gap. -/
theorem mixture_balanced_gap (x y w : ℝ) :
    mixedB (balancedLaw x y) w - accuracyB (balancedLaw x y) (1/2) =
      (1/3-w) * (2*x*y*(6-5*x)*(6-5*y)/81) := by
  sorry

/-- Theorem 1, uniform two-locus improvement. -/
theorem universal_improvement (x y : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hy0 : 0 < y) (hy1 : y < 1) :
    accuracyC (caterpillarLaw x y) (1/2) < mixedC (caterpillarLaw x y) (1/3) ∧
    accuracyB (balancedLaw x y) (1/2) = mixedB (balancedLaw x y) (1/3) := by
  sorry

/-- Theorem 1, quantitative gain lower bound. -/
theorem catGain_lower_bound (x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    x*y/81*((1-x)+2*y*(1-y)) ≤ catGain x y := by
  sorry

/-- Theorem 1(2), unique universal mixing weight. -/
theorem unique_mixture_weight (w : ℝ)
    (hdom : ∀ x y : ℝ, 0 < x → x < 1 → 0 < y → y < 1 →
      accuracyC (caterpillarLaw x y) (1/2) ≤ mixedC (caterpillarLaw x y) w ∧
      accuracyB (balancedLaw x y) (1/2) ≤ mixedB (balancedLaw x y) w) : w = 1/3 := by
  sorry

/-- Theorem 1(3), no alternative fixed numbering dominates. -/
theorem no_fixed_improvement (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hne : a ≠ 1/2) :
    accuracyC (caterpillarLaw (1/2) (1/2)) a < accuracyC (caterpillarLaw (1/2) (1/2)) (1/2) ∨
    accuracyB (balancedLaw (1/2) (1/2)) a < accuracyB (balancedLaw (1/2) (1/2)) (1/2) ∨
    accuracyC (caterpillarLaw (99/100) (99/100)) a <
      accuracyC (caterpillarLaw (99/100) (99/100)) (1/2) := by
  sorry

/-- Theorem 3, all caterpillar maximizers. -/
theorem optimal_caterpillar_iff (x y a : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hy0 : 0 < y) (hy1 : y < 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    accuracyC (caterpillarLaw x y) a = max (riskC 1 x y) (riskC 5 x y) ↔
      (InCell 1 a ∧ catBoundary x y ≤ 0) ∨ (InCell 5 a ∧ 0 ≤ catBoundary x y) := by
  sorry

/-- Theorem 3, all balanced maximizers. -/
theorem optimal_balanced_iff (x y a : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hy0 : 0 < y) (hy1 : y < 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    accuracyB (balancedLaw x y) a = max (riskB 0 x y) (riskB 5 x y) ↔
      (a = 0 ∧ balBoundary x y ≤ 0) ∨ (1/2 < a ∧ a < 1 ∧ 0 ≤ balBoundary x y) := by
  sorry

/-- Theorem 4, exact failure at three loci. -/
theorem three_locus_boundary :
    (1/3 : ℚ)*balancedThreeQ (1/4)+(2/3 : ℚ)*balancedThreeQ (3/4)-balancedThreeQ (1/2) =
      -3619/93312 := by
  sorry

end ExactStarChallenge
