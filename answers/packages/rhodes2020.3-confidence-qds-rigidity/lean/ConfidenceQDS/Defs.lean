import Mathlib

/-!
Pure statement definitions.  No result from the research proof is imported here.
The formal tree representation is a caterpillar rank order: on four distinct
leaves the two lowest ranks form one side of the displayed quartet.  Injections
into `Nat` are exactly linear orders on the finite leaf set, so every such input
is a genuine binary caterpillar, with its two extreme pairs as cherries.
-/

namespace ConfidenceQDS

def Distinct4 {α : Type*} (x y u v : α) : Prop :=
  x ≠ y ∧ x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v ∧ u ≠ v

structure Five (n : ℕ) where
  a : Fin n
  b : Fin n
  r : Fin n
  s : Fin n
  t : Fin n
  ab : a ≠ b
  ar : a ≠ r
  as_ : a ≠ s
  at_ : a ≠ t
  br : b ≠ r
  bs : b ≠ s
  bt : b ≠ t
  rs : r ≠ s
  rt : r ≠ t
  st : s ≠ t

/-- `xy|uv` is the displayed quartet of the rank caterpillar. -/
def Together {n : ℕ} (rank : Fin n → ℕ) (x y u v : Fin n) : Prop :=
  (rank x < rank u ∧ rank x < rank v ∧ rank y < rank u ∧ rank y < rank v) ∨
  (rank u < rank x ∧ rank u < rank y ∧ rank v < rank x ∧ rank v < rank y)

/-- One ordered completion.  Summing both orders of the other two leaves gives
the factor 2 in Rhodes's QDS separation distance. -/
noncomputable def contribution {n : ℕ} (W : Finset (Fin n) → ℝ)
    (rank : Fin n → ℕ) (x y u v : Fin n) : ℝ := by
  letI : Decidable (Distinct4 x y u v ∧ ¬ Together rank x y u v) := by
    unfold Distinct4 Together
    infer_instance
  exact if Distinct4 x y u v ∧ ¬ Together rank x y u v then W {x, y, u, v} else 0

/-- The separation part of QDS.  The omitted `2*n-4` is common to all
off-diagonal entries and cancels in every cherry four-point equality. -/
noncomputable def distance {n : ℕ} (W : Finset (Fin n) → ℝ)
    (rank : Fin n → ℕ) (x y : Fin n) : ℝ :=
  ∑ u : Fin n, ∑ v : Fin n, contribution W rank x y u v

def IsFirstCherry {n : ℕ} (rank : Fin n → ℕ) (a b : Fin n) : Prop :=
  a ≠ b ∧ ∀ x, x ≠ a → x ≠ b → rank a < rank x ∧ rank b < rank x

/-- A necessary condition for the distance to be additive on each input
caterpillar, allowing arbitrary real pendant-edge corrections. -/
def UniversalCherryAdditivity {n : ℕ} (W : Finset (Fin n) → ℝ) : Prop :=
  ∀ rank : Fin n → ℕ, Function.Injective rank →
    ∀ a b c d : Fin n, Distinct4 a b c d → IsFirstCherry rank a b →
      distance W rank a c + distance W rank b d =
        distance W rank a d + distance W rank b c

def UniformOnQuartets {n : ℕ} (W : Finset (Fin n) → ℝ) : Prop :=
  ∀ S T : Finset (Fin n), S.card = 4 → T.card = 4 → W S = W T

/-- Order: a,b, all other taxa in their numeric order, t,r,s. -/
def rankOne {n : ℕ} (F : Five n) (x : Fin n) : ℕ :=
  if x = F.a then 0 else if x = F.b then 1 else
  if x = F.r then n + 3 else if x = F.s then n + 4 else
  if x = F.t then n + 2 else x.val + 2

/-- Order: a,b, all other taxa in their numeric order, s,r,t. -/
def rankTwo {n : ℕ} (F : Five n) (x : Fin n) : ℕ :=
  if x = F.a then 0 else if x = F.b then 1 else
  if x = F.r then n + 3 else if x = F.s then n + 2 else
  if x = F.t then n + 4 else x.val + 2

noncomputable def cherryDefect {n : ℕ} (W : Finset (Fin n) → ℝ)
    (rank : Fin n → ℕ) (F : Five n) : ℝ :=
  distance W rank F.a F.r + distance W rank F.b F.s -
    distance W rank F.a F.s - distance W rank F.b F.r

/-- Concrete six-taxon input: every quartet is displayed by the caterpillar
0,1,2,3,4,5; only the 1235 quartet has a nonunit weight. -/
noncomputable def exampleWeight (t : ℝ) (Q : Finset (Fin 6)) : ℝ :=
  if Q = {1, 2, 3, 5} then t else 1

noncomputable def exampleDistance (t : ℝ) (x y : Fin 6) : ℝ :=
  if x = y then 0 else distance (exampleWeight t) Fin.val x y + 8

def pairAt (k : Fin 15) : Fin 6 × Fin 6 :=
  ![(0,1), (0,2), (0,3), (0,4), (0,5),
    (1,2), (1,3), (1,4), (1,5), (2,3),
    (2,4), (2,5), (3,4), (3,5), (4,5)] k

noncomputable def njCriterion (t : ℝ) (k : Fin 15) : ℝ :=
  let x := (pairAt k).1
  let y := (pairAt k).2
  4 * exampleDistance t x y -
    (∑ z : Fin 6, exampleDistance t x z) -
    (∑ z : Fin 6, exampleDistance t y z)

def IsNJMinimum (t : ℝ) (k : Fin 15) : Prop :=
  ∀ j : Fin 15, njCriterion t k ≤ njCriterion t j

noncomputable def normalizedDistance (t : ℝ) (x y : Fin 6) : ℝ :=
  if x = y then 0 else
    distance (fun Q => exampleWeight t Q / t) Fin.val x y + 8

noncomputable def normalizedCriterion (t : ℝ) (k : Fin 15) : ℝ :=
  let x := (pairAt k).1
  let y := (pairAt k).2
  4 * normalizedDistance t x y -
    (∑ z : Fin 6, normalizedDistance t x z) -
    (∑ z : Fin 6, normalizedDistance t y z)

def IsNormalizedMinimum (t : ℝ) (k : Fin 15) : Prop :=
  ∀ j : Fin 15, normalizedCriterion t k ≤ normalizedCriterion t j


noncomputable def criterionTable (t : ℝ) : Fin 15 → ℝ :=
  ![-4*t-124, -4*t-100, -4*t-84, -80, -4*t-76,
    -8*t-96, -88, -4*t-76, -80, -96,
    -4*t-84, -88, -4*t-100, -8*t-96, -4*t-124]


end ConfidenceQDS
