module

public import Mathlib

/-! # Quadratic Gröbner bases for the two seven-vertex homogeneous binary tree models

The four transition parameters are independent. A raw column counts oriented edges
for one complete binary state assignment, ordered by (00, 01, 10, 11). The two shapes
exhaust the rooted full binary trees on seven vertices, up to relabelling.

The first theorem checks the unique minimum-weight quadratic in each fibre and
rational cone separation for disjoint allowable supports. The second gives
the reduced basis in the full state-variable ring, including the linear
duplicate-column binomials. The last two statements give the complete cubic
fibre and obstruction to quadratic generation for the 19-vertex binary tree. -/

@[expose] public section

-- BEGIN SHARED DEFINITIONS
open scoped BigOperators

namespace SevenNode

inductive Shape where
  | balanced
  | caterpillar
  deriving DecidableEq

abbrev State := Fin 7 → Fin 2
abbrev Grade := Fin 4 → ℕ
abbrev Monomial := State →₀ ℕ
abbrev Poly := MvPolynomial State ℂ

def parents : Shape → Fin 6 → Fin 7
  | .balanced => ![0, 0, 1, 1, 2, 2]
  | .caterpillar => ![0, 0, 1, 1, 3, 3]

def rawColumn (shape : Shape) (s : State) : Grade := fun j =>
  (Finset.univ.filter (fun e : Fin 6 =>
    2 * (s (parents shape e)).val + (s e.succ).val = j.val)).card

def columnCount : Shape → ℕ
  | .balanced => 32
  | .caterpillar => 36

abbrev Index (shape : Shape) := Fin (columnCount shape)

/-- Distinct raw columns in increasing lexicographic order. -/
def column : (shape : Shape) → Index shape → Grade
  | .balanced => ![![0, 0, 0, 6], ![0, 0, 1, 5], ![0, 0, 2, 4], ![0, 0, 3, 3],
     ![0, 0, 4, 2], ![0, 2, 0, 4], ![0, 2, 1, 3], ![0, 2, 2, 2],
     ![0, 2, 3, 1], ![0, 2, 4, 0], ![0, 4, 2, 0], ![1, 1, 1, 3],
     ![1, 1, 2, 2], ![1, 1, 3, 1], ![1, 3, 0, 2], ![1, 3, 1, 1],
     ![1, 3, 2, 0], ![2, 0, 1, 3], ![2, 0, 2, 2], ![2, 0, 3, 1],
     ![2, 2, 0, 2], ![2, 2, 1, 1], ![2, 2, 2, 0], ![2, 4, 0, 0],
     ![3, 1, 0, 2], ![3, 1, 1, 1], ![3, 1, 2, 0], ![3, 3, 0, 0],
     ![4, 0, 2, 0], ![4, 2, 0, 0], ![5, 1, 0, 0], ![6, 0, 0, 0]]
  | .caterpillar => ![![0, 0, 0, 6], ![0, 0, 1, 5], ![0, 0, 2, 4], ![0, 0, 3, 3],
     ![0, 0, 4, 2], ![0, 2, 0, 4], ![0, 2, 1, 3], ![0, 2, 2, 2],
     ![0, 2, 3, 1], ![0, 2, 4, 0], ![0, 4, 1, 1], ![0, 4, 2, 0],
     ![1, 1, 0, 4], ![1, 1, 1, 3], ![1, 1, 2, 2], ![1, 1, 3, 1],
     ![1, 1, 4, 0], ![1, 3, 0, 2], ![1, 3, 1, 1], ![1, 3, 2, 0],
     ![2, 0, 1, 3], ![2, 0, 2, 2], ![2, 0, 3, 1], ![2, 2, 0, 2],
     ![2, 2, 1, 1], ![2, 2, 2, 0], ![2, 4, 0, 0], ![3, 1, 0, 2],
     ![3, 1, 1, 1], ![3, 1, 2, 0], ![3, 3, 0, 0], ![4, 0, 1, 1],
     ![4, 0, 2, 0], ![4, 2, 0, 0], ![5, 1, 0, 0], ![6, 0, 0, 0]]

def weight : (shape : Shape) → Index shape → ℕ
  | .balanced => ![13653, 13669, 13613, 12631, 12688, 6807, 6815, 6726,
     5793, 5987, 2612, 10318, 10068, 9825, 4943, 4002,
     4018, 13677, 13670, 12745, 6831, 6783, 7330, 1,
     10166, 10166, 8752, 3400, 10166, 6791, 10166, 13533]
  | .caterpillar => ![27680, 22778, 17711, 12825, 7908, 20546, 15184, 10266,
     5199, 1, 8082, 3196, 21106, 16172, 11861, 6514,
     4036, 14250, 8626, 3838, 16304, 11026, 7892, 14367,
     9154, 3940, 7691, 14351, 8743, 3873, 7758, 7892,
     7892, 7809, 7892, 7860]

def code (s : State) : ℕ := ∑ i : Fin 7, (s i).val * 2 ^ (6 - i.val)

def IsRepresentative (shape : Shape) (s : State) : Prop :=
  ∀ t : State, rawColumn shape t = rawColumn shape s → code s ≤ code t

noncomputable def priority (shape : Shape) (s : State) : ℕ := by
  classical
  exact if IsRepresentative shape s then code s else 128 + code s

noncomputable def rawWeight (shape : Shape) (s : State) : ℕ := by
  classical
  exact ∑ i : Index shape, if column shape i = rawColumn shape s then weight shape i else 0

def totalDegree (m : Monomial) : ℕ := m.sum (fun _ n => n)

noncomputable def totalWeight (shape : Shape) (m : Monomial) : ℕ :=
  m.sum (fun s n => n * rawWeight shape s)

noncomputable def Less (shape : Shape) (m n : Monomial) : Prop :=
  totalDegree m < totalDegree n ∨
    (totalDegree m = totalDegree n ∧
      (totalWeight shape m < totalWeight shape n ∨
        (totalWeight shape m = totalWeight shape n ∧
          ∃ s : State, m s < n s ∧
            ∀ t : State, priority shape s < priority shape t → m t = n t)))

def pairGrade (shape : Shape) (i j : Index shape) : Grade :=
  column shape i + column shape j

def Minimum (shape : Shape) (i j : Index shape) : Prop :=
  i ≤ j ∧ ∀ a b : Index shape, a ≤ b → pairGrade shape i j = pairGrade shape a b →
    weight shape i + weight shape j ≤ weight shape a + weight shape b

def Allowable (shape : Shape) (U : Finset (Index shape)) : Prop :=
  ∀ i ∈ U, ∀ j ∈ U, i < j → Minimum shape i j

def unitGrade (shape : Shape) (U : Finset (Index shape)) (j : Fin 4) : ℚ :=
  ∑ i ∈ U, (column shape i j : ℚ)

def HasCollision (shape : Shape) (U V : Finset (Index shape)) : Prop :=
  ∃ x y : Index shape → ℚ,
    (∀ i, 0 ≤ x i ∧ 0 ≤ y i) ∧
    (∀ i, i ∉ U ∨ ¬ Minimum shape i i → x i = 0) ∧
    (∀ i, i ∉ V ∨ ¬ Minimum shape i i → y i = 0) ∧
    ∀ j, (∑ i : Index shape, (x i - y i) * (column shape i j : ℚ)) =
      unitGrade shape V j - unitGrade shape U j

/-- The two finite conditions checked by the weight and cone certificate. -/
def SupportCertificate (shape : Shape) : Prop :=
  (∀ i j : Index shape, i ≤ j →
    ∃! ab : Index shape × Index shape,
      Minimum shape ab.1 ab.2 ∧ pairGrade shape ab.1 ab.2 = pairGrade shape i j) ∧
  (∀ U V : Finset (Index shape), U.Nonempty → V.Nonempty → Disjoint U V →
    Allowable shape U → Allowable shape V → ¬ HasCollision shape U V)

def unit (s : State) : Monomial := Finsupp.single s 1

/-- The oriented linear duplicate rules and the representative quadratic rules. -/
def Rule (shape : Shape) (m n : Monomial) : Prop :=
  (∃ s t : State, ¬ IsRepresentative shape s ∧ IsRepresentative shape t ∧
    rawColumn shape s = rawColumn shape t ∧ m = unit s ∧ n = unit t) ∨
  (∃ (s t u v : State) (i j a b : Index shape),
    IsRepresentative shape s ∧ IsRepresentative shape t ∧
    IsRepresentative shape u ∧ IsRepresentative shape v ∧
    column shape i = rawColumn shape s ∧ column shape j = rawColumn shape t ∧
    column shape a = rawColumn shape u ∧ column shape b = rawColumn shape v ∧
    i ≤ j ∧ ¬ Minimum shape i j ∧ Minimum shape a b ∧
    pairGrade shape i j = pairGrade shape a b ∧
    m = unit s + unit t ∧ n = unit u + unit v)

noncomputable def image (shape : Shape) :
    Poly →+* MvPolynomial (Fin 4) ℂ :=
  MvPolynomial.eval₂Hom (RingHom.id ℂ)
    (fun s => ∏ i : Fin 4, (MvPolynomial.X i) ^ rawColumn shape s i)

noncomputable def Leading (shape : Shape) (p : Poly) (m : Monomial) : Prop :=
  m ∈ p.support ∧ ∀ n ∈ p.support, n = m ∨ Less shape n m

def Divides (m n : Monomial) : Prop := ∀ s, m s ≤ n s

/-- Leading-divisibility and reducedness for the monic binomials encoded by the rules. -/
noncomputable def ReducedBasis (shape : Shape) : Prop :=
  (∀ m n, Rule shape m n →
    image shape (MvPolynomial.monomial m 1 - MvPolynomial.monomial n 1) = 0 ∧
    Leading shape (MvPolynomial.monomial m 1 - MvPolynomial.monomial n 1) m) ∧
  (∀ p : Poly, p ≠ 0 → image shape p = 0 →
    ∃ m, Leading shape p m ∧ ∃ a b, Rule shape a b ∧ Divides a m) ∧
  (∀ m n a b, Rule shape m n → Rule shape a b →
    (m = a ∧ n = b ∨ ¬ Divides a m) ∧ ¬ Divides a n)

def RuleLeads (shape : Shape) (d : ℕ) : Set Monomial :=
  {m | totalDegree m = d ∧ ∃ n, Rule shape m n}

def linearCount : Shape → ℕ
  | .balanced => 96
  | .caterpillar => 92

def quadraticCount : Shape → ℕ
  | .balanced => 345
  | .caterpillar => 469


/-- Parents of the 19-vertex full binary tree in child order. -/
def largerParents : Fin 18 → Fin 19 :=
  ![0, 0, 2, 2, 3, 3, 4, 4, 1, 1, 5, 5, 6, 6, 7, 7, 8, 8]

abbrev LargerState := Fin 19 → Fin 2
abbrev LargerPoly := MvPolynomial LargerState ℂ

def largerColumn (s : LargerState) : Grade := fun j =>
  (Finset.univ.filter (fun e : Fin 18 =>
    2 * (s (largerParents e)).val + (s e.succ).val = j.val)).card

def columnCode (c : Grade) : ℕ := ∑ j : Fin 4, c j * 19 ^ (3 - j.val)

def A : Grade := ![18, 0, 0, 0]
def B : Grade := ![14, 0, 1, 3]
def C : Grade := ![6, 0, 3, 9]

def largerFiber : Set (Grade × Grade × Grade) :=
  {x | let (u, v, w) := x
       u ∈ Set.range largerColumn ∧ v ∈ Set.range largerColumn ∧ w ∈ Set.range largerColumn ∧
         columnCode u ≤ columnCode v ∧ columnCode v ≤ columnCode w ∧
         u + v + w = ![42, 0, 3, 9]}

noncomputable def largerMap : LargerPoly →+* MvPolynomial (Fin 4) ℂ :=
  MvPolynomial.eval₂Hom (RingHom.id ℂ)
    (fun s => ∏ i : Fin 4, (MvPolynomial.X i) ^ largerColumn s i)

noncomputable def largerIdeal : Ideal LargerPoly := RingHom.ker largerMap

noncomputable def degreeAtMostTwo : Set LargerPoly :=
  {f | f ∈ largerIdeal ∧ ∀ m ∈ f.support, m.sum (fun _ exponent => exponent) ≤ 2}

end SevenNode
-- END SHARED DEFINITIONS

namespace SevenNodeChallenge

open SevenNode

theorem support_certificate (shape : Shape) : SupportCertificate shape := by
  sorry

theorem seven_node_basis (shape : Shape) :
    ReducedBasis shape ∧
      (RuleLeads shape 1).ncard = linearCount shape ∧
      (RuleLeads shape 2).ncard = quadraticCount shape := by
  sorry

theorem larger_fiber :
    largerFiber = {(C, A, A), (B, B, B)} := by
  sorry

theorem larger_no_quadratic_basis :
    ¬ ∃ G : Set LargerPoly, G ⊆ degreeAtMostTwo ∧ Ideal.span G = largerIdeal := by
  sorry

end SevenNodeChallenge
