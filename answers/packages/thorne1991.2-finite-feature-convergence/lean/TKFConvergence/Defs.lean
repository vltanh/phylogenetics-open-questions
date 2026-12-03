import Mathlib

/-!
Definitions for the ordered ancestral-link likelihood of TKF91.

`replaced a b tail` is a deleted ancestral letter that has a nonempty descendant
block. It is not a substitution. In a padded alignment it is `D I^(1+|tail|)`.
This distinction is retained by the original 1991 model.

The factor formulas below are definitions of the likelihood obtained from the
published TKF91 transition probabilities. The continuous-time construction is
background; no alternative stochastic process is introduced here.
-/

namespace TKFConvergence

open scoped BigOperators

noncomputable section

abbrev Letter := Fin 4
abbrev Feature := Fin 6 → ℕ
abbrev Counts := Fin 8 → ℕ

inductive Block where
  | kept (a b : Letter) (tail : List Letter)
  | extinct (a : Letter)
  | replaced (a b : Letter) (tail : List Letter)
  deriving DecidableEq

def Block.source : Block → Letter
  | .kept a _ _ => a
  | .extinct a => a
  | .replaced a _ _ => a

def Block.output : Block → List Letter
  | .kept _ b tail => b :: tail
  | .extinct _ => []
  | .replaced _ b tail => b :: tail

def Block.tail : Block → List Letter
  | .kept _ _ tail => tail
  | .extinct _ => []
  | .replaced _ _ tail => tail

/-- Four identity classes, mismatches, replacement heads, pure deaths, tails. -/
def Block.atom : Block → Fin 8
  | .kept a b _ => if a = b then ⟨b.val, by omega⟩ else 4
  | .extinct _ => 6
  | .replaced _ _ _ => 5

structure History where
  «prefix» : List Letter
  blocks : List Block
  deriving DecidableEq

def outputs : List Block → List Letter
  | [] => []
  | b :: bs => b.output ++ outputs bs

def History.source (h : History) : List Letter := h.blocks.map Block.source
def History.output (h : History) : List Letter := h.prefix ++ outputs h.blocks

def Fits (x y : List Letter) (h : History) : Prop :=
  h.source = x ∧ h.output = y

def oneCount (j : Fin 8) : Counts := fun i => if i = j then 1 else 0
def tailCount (n : ℕ) : Counts := fun i => if i = 7 then n else 0
def Block.counts (b : Block) : Counts := oneCount b.atom + tailCount b.tail.length

def blockCounts : List Block → Counts
  | [] => 0
  | b :: bs => b.counts + blockCounts bs

def History.counts (h : History) : Counts :=
  tailCount h.prefix.length + blockCounts h.blocks

def restrictCounts (c : Counts) : Feature :=
  ![c 0, c 1, c 2, c 3, c 4, c 5]

def History.feature (h : History) : Feature := restrictCounts h.counts
def featureMass (f : Feature) : ℕ := ∑ i, f i

def liftedCounts (m n : ℕ) (f : Feature) : Counts :=
  ![f 0, f 1, f 2, f 3, f 4, f 5,
    m - featureMass f, n - featureMass f]

structure Indel where
  immortal : ℝ
  birth : ℝ
  death : ℝ
  homology : ℝ
  replacement : ℝ

structure Parameters where
  pi : Letter → ℝ
  z : ℝ
  indel : Indel

def f81 (pi : Letter → ℝ) (z : ℝ) (a b : Letter) : ℝ :=
  (if a = b then z else 0) + (1 - z) * pi b

def wordMass (pi : Letter → ℝ) (w : List Letter) : ℝ := (w.map pi).prod

def tailMass (p : Parameters) (w : List Letter) : ℝ :=
  wordMass p.pi w * p.indel.birth ^ w.length

def rawBlock (p : Parameters) : Block → ℝ
  | .kept a b tail =>
      p.pi a * f81 p.pi p.z a b * p.indel.homology * tailMass p tail
  | .extinct a => p.pi a * p.indel.death
  | .replaced a b tail =>
      p.pi a * p.pi b * p.indel.replacement * tailMass p tail

def rawBlocks (p : Parameters) : List Block → ℝ
  | [] => 1
  | b :: bs => rawBlock p b * rawBlocks p bs

def rawLikelihood (rho : ℝ) (p : Parameters) (h : History) : ℝ :=
  (1 - rho) * rho ^ h.source.length * p.indel.immortal *
    tailMass p h.prefix * rawBlocks p h.blocks

def atomWeights (p : Parameters) : Fin 8 → ℝ :=
  ![p.indel.homology * (1 - p.z + p.z / p.pi 0),
    p.indel.homology * (1 - p.z + p.z / p.pi 1),
    p.indel.homology * (1 - p.z + p.z / p.pi 2),
    p.indel.homology * (1 - p.z + p.z / p.pi 3),
    p.indel.homology * (1 - p.z),
    p.indel.replacement, p.indel.death, p.indel.birth]

def monomial (w : Fin 8 → ℝ) (c : Counts) : ℝ := ∏ i, w i ^ c i

def groupedLikelihood (rho : ℝ) (p : Parameters)
    (x y : List Letter) (c : Counts) : ℝ :=
  (1 - rho) * rho ^ x.length * wordMass p.pi x * wordMass p.pi y *
    p.indel.immortal * monomial (atomWeights p) c

def featureLikelihood (rho : ℝ) (p : Parameters)
    (x y : List Letter) (f : Feature) : ℝ :=
  groupedLikelihood rho p x y (liftedCounts x.length y.length f)

/-- The compact scalar domain includes zero-time and saturation limits. -/
abbrev UnitInterval := Set.Icc (0 : ℝ) 1
abbrev Square := UnitInterval × UnitInterval

/-- Published TKF91 factors, with rho=lambda/mu and u=mu*t. -/
def standardIndel (rho u : ℝ) : Indel :=
  let e := Real.exp (-((1 - rho) * u))
  let den := 1 - rho * e
  let birth := rho * (1 - e) / den
  let death := (1 - e) / den
  { immortal := 1 - birth
    birth := birth
    death := death
    homology := Real.exp (-u) * (1 - birth)
    replacement := (1 - Real.exp (-u) - death) * (1 - birth) }

/-- Rational reparametrization: rho=a/b, x=exp(-mu*t/b), z=exp(-s*t). -/
def rationalIndel (a b : ℕ) (x : ℝ) : Indel :=
  let rho : ℝ := (a : ℝ) / b
  let den := 1 - rho * x ^ (b - a)
  let birth := rho * (1 - x ^ (b - a)) / den
  let death := (1 - x ^ (b - a)) / den
  { immortal := 1 - birth
    birth := birth
    death := death
    homology := x ^ b * (1 - birth)
    replacement := (1 - x ^ b - death) * (1 - birth) }

def squareParameters (a b : ℕ) (pi : Letter → ℝ) (t : Square) : Parameters :=
  { pi := pi, z := t.2.val, indel := rationalIndel a b t.1.val }

def squareScore (a b : ℕ) (pi : Letter → ℝ) (x y : List Letter)
    (f : Feature) (t : Square) : ℝ :=
  featureLikelihood ((a : ℝ) / b) (squareParameters a b pi t) x y f

/-- A box is used only to make the realized feature set manifestly finite. -/
abbrev BoundedFeature (d s : ℕ) := Fin d → Fin (s + 1)

abbrev BudgetFeature (d s : ℕ) :=
  { f : BoundedFeature d s // (∑ i, (f i).val) ≤ s }

noncomputable instance budgetFeatureFintype (d s : ℕ) : Fintype (BudgetFeature d s) :=
  Fintype.ofFinite _

def natFeature {d s : ℕ} (f : BoundedFeature d s) : Fin d → ℕ := fun i => (f i).val

def Realized (x y : List Letter)
    (f : BoundedFeature 6 (min x.length y.length)) : Prop :=
  ∃ h : History, Fits x y h ∧ h.feature = natFeature f

abbrev RealizedFeature (x y : List Letter) :=
  { f : BoundedFeature 6 (min x.length y.length) // Realized x y f }

noncomputable instance realizedFeatureFintype (x y : List Letter) :
    Fintype (RealizedFeature x y) := Fintype.ofFinite _

def RepresentativeSystem (x y : List Letter) (r : RealizedFeature x y → History) : Prop :=
  ∀ f, Fits x y (r f) ∧ (r f).feature = natFeature f.val

def budgetMultiset {d s : ℕ} (f : BoundedFeature d s) : Multiset (Option (Fin d)) :=
  (∑ i, Multiset.replicate (f i).val (some i)) +
    Multiset.replicate (s - ∑ i, (f i).val) none

def JcFeature (h : History) : Fin 3 → ℕ :=
  ![h.feature 0 + h.feature 1 + h.feature 2 + h.feature 3,
    h.feature 4, h.feature 5]

def RealizedJc (x y : List Letter)
    (f : BoundedFeature 3 (min x.length y.length)) : Prop :=
  ∃ h : History, Fits x y h ∧ JcFeature h = natFeature f

abbrev RealizedJcFeature (x y : List Letter) :=
  { f : BoundedFeature 3 (min x.length y.length) // RealizedJc x y f }

noncomputable instance realizedJcFeatureFintype (x y : List Letter) :
    Fintype (RealizedJcFeature x y) := Fintype.ofFinite _

def jcLift (f : Fin 3 → ℕ) : Feature := ![f 0, 0, 0, 0, f 1, f 2]

def jcPi (_ : Letter) : ℝ := 1 / 4

def oneMismatch : History := ⟨[], [.kept 0 1 []]⟩
def tieLeft : History := ⟨[], [.kept 0 0 [], .extinct 0]⟩
def tieRight : History := ⟨[], [.extinct 0, .kept 0 0 []]⟩

def ExactFit {F Θ : Type*} (score : F → Θ → ℝ) (fit : F → Θ) : Prop :=
  ∀ f t, score f t ≤ score f (fit f)

def CanonicalMaximum {F Θ : Type*} (score : F → Θ → ℝ) (rank : F → ℕ)
    (t : Θ) (f : F) : Prop :=
  (∀ g, score g t ≤ score f t) ∧
  ∀ g, score g t = score f t → rank f ≤ rank g

def Better {F : Type*} (profile : F → ℝ) (rank : F → ℕ) (f g : F) : Prop :=
  profile f < profile g ∨ (profile f = profile g ∧ rank g < rank f)

end

end TKFConvergence
