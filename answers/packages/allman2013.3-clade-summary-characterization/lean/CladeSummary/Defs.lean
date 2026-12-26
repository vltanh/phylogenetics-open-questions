import Mathlib

/-!
Statement-only definitions for marginal-clade reconstruction of generalized STAR.
Trees are literal rooted binary trees. Child order is immaterial to every statistic
used below. `Valid` requires each taxon to occur once, and `Complete` fixes the
taxon set. Clades include singleton and full-set clades, whose probabilities are
one; keeping these harmless coordinates simplifies the exact tree recursion.
-/

namespace CladeSummary

noncomputable section

inductive Tree where
  | tip : ℕ → Tree
  | fork : Tree → Tree → Tree
  deriving DecidableEq, Repr

namespace Tree

def leaves : Tree → Finset ℕ
  | .tip x => {x}
  | .fork L R => L.leaves ∪ R.leaves

def leafCount : Tree → ℕ
  | .tip _ => 1
  | .fork L R => L.leafCount + R.leafCount

def Valid : Tree → Prop
  | .tip _ => True
  | .fork L R => L.Valid ∧ R.Valid ∧ Disjoint L.leaves R.leaves

/-- The actual descendant leaf set of every vertex, including tips and root. -/
def clades : Tree → List (Finset ℕ)
  | .tip x => [{x}]
  | .fork L R => (L.leaves ∪ R.leaves) :: (L.clades ++ R.clades)

/-- Sum a feature over vertices. Validity makes these distinct clades. -/
def cladeSum (f : Finset ℕ → ℝ) : Tree → ℝ
  | .tip x => f {x}
  | .fork L R => f (L.leaves ∪ R.leaves) + cladeSum f L + cladeSum f R

/-- Literal depth of the most recent common ancestor, for distinct present taxa. -/
def mrcaDepth : Tree → ℕ → ℕ → ℕ
  | .tip _, _, _ => 0
  | .fork L R, i, j =>
      if i ∈ L.leaves ∧ j ∈ L.leaves then 1 + mrcaDepth L i j
      else if i ∈ R.leaves ∧ j ∈ R.leaves then 1 + mrcaDepth R i j
      else 0

end Tree

def ind (p : Prop) : ℝ := by
  classical
  exact if p then 1 else 0

def cladeIndicator (T : Tree) (C : Finset ℕ) : ℝ := ind (C ∈ T.clades)

def shares (i j : ℕ) (C : Finset ℕ) : ℝ := ind (i ∈ C ∧ j ∈ C)

/-- An explicitly finite distribution; positivity/normalization are separate. -/
structure Law where
  size : ℕ
  tree : Fin size → Tree
  weight : Fin size → ℝ

def IsLaw (μ : Law) : Prop :=
  (∀ k, 0 ≤ μ.weight k) ∧ (∑ k, μ.weight k) = 1

def Complete (n : ℕ) (μ : Law) : Prop :=
  ∀ k, (μ.tree k).Valid ∧ (μ.tree k).leaves = Finset.range n

def mean (μ : Law) (f : Tree → ℝ) : ℝ := ∑ k, μ.weight k * f (μ.tree k)

def cladeProbability (μ : Law) (C : Finset ℕ) : ℝ :=
  mean μ (fun T => cladeIndicator T C)

def depthMean (μ : Law) (i j : ℕ) (f : ℕ → ℝ) : ℝ :=
  mean μ (fun T => f (T.mrcaDepth i j))

def starDistance (a : ℕ → ℝ) (μ : Law) (i j : ℕ) : ℝ :=
  2 * depthMean μ i j a

def sharedSummary (n : ℕ) (μ : Law) (i j : ℕ) : ℝ :=
  ∑ C ∈ (Finset.range n).powerset, cladeProbability μ C * shares i j C

def CladeDetermined (n : ℕ) (a : ℕ → ℝ) : Prop :=
  ∀ μ ν : Law, IsLaw μ → IsLaw ν → Complete n μ → Complete n ν →
    (∀ C, cladeProbability μ C = cladeProbability ν C) →
    ∀ i j : ℕ, i < n → j < n → i ≠ j →
      starDistance a μ i j = starDistance a ν i j

def AffineOn (n : ℕ) (a : ℕ → ℝ) : Prop :=
  ∃ A B : ℝ, ∀ k : ℕ, k + 2 ≤ n → a k = A + B * k

def curvature (a : ℕ → ℝ) (d : ℕ) : ℝ :=
  a d - 2 * a (d + 1) + a (d + 2)

/-- The hinge moment records the mean excess MRCA depth above d+1. -/
def hinge (d k : ℕ) : ℝ := (k - (d + 1) : ℕ)

def hingeMoment (μ : Law) (i j d : ℕ) : ℝ := depthMean μ i j (hinge d)

def reconstructed (n : ℕ) (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  a 0 + (a 1 - a 0) * k +
    ∑ d ∈ Finset.range (n - 3), curvature a d * hinge d k

/-- A fixed binary subtree on 3,4,...,r+3. -/
def tail : ℕ → Tree
  | 0 => .tip 3
  | r + 1 => .fork (tail r) (.tip (r + 4))

/-- Attach d outer singleton taxa start,...,start+d-1 above a tree. -/
def wrap (start : ℕ) : ℕ → Tree → Tree
  | 0, T => T
  | d + 1, T => .fork (.tip (start + d)) (wrap start d T)

def positiveGadget (r : ℕ) : Fin 3 → Tree :=
  let A := Tree.tip 0
  let B := Tree.tip 1
  let C := Tree.tip 2
  let D := tail r
  ![.fork (.fork (.fork A B) C) D,
    .fork (.fork A C) (.fork B D),
    .fork A (.fork (.fork C D) B)]

def negativeGadget (r : ℕ) : Fin 3 → Tree :=
  let A := Tree.tip 0
  let B := Tree.tip 1
  let C := Tree.tip 2
  let D := tail r
  ![.fork (.fork (.fork A C) B) D,
    .fork A (.fork (.fork B D) C),
    .fork (.fork A B) (.fork C D)]

def uniformThree (trees : Fin 3 → Tree) : Law :=
  ⟨3, trees, fun _ => 1 / 3⟩

def positiveLaw (d r : ℕ) : Law :=
  uniformThree (fun k => wrap (r + 4) d (positiveGadget r k))

def negativeLaw (d r : ℕ) : Law :=
  uniformThree (fun k => wrap (r + 4) d (negativeGadget r k))

/-- A fixed family of additional expected tree features permits affine-linear
recovery of every hinge moment for the focal pair 0,1. The marginal-clade
coefficients and the auxiliary coefficients may depend on the target moment. -/
def HasLinearHingeReconstruction (n m : ℕ) (F : Fin m → Tree → ℝ) : Prop :=
  ∃ (c : Fin (n - 3) → ℝ) (b : Fin (n - 3) → Finset ℕ → ℝ)
      (A : Fin (n - 3) → Fin m → ℝ),
    ∀ μ : Law, IsLaw μ → Complete n μ → ∀ d : Fin (n - 3),
      hingeMoment μ 0 1 d = c d +
        (∑ C ∈ (Finset.range n).powerset, b d C * cladeProbability μ C) +
        ∑ j : Fin m, A d j * mean μ (F j)

def featureGap (n m : ℕ) (F : Fin m → Tree → ℝ)
    (d : Fin (n - 3)) (j : Fin m) : ℝ :=
  mean (positiveLaw d (n - (d + 4))) (F j) -
    mean (negativeLaw d (n - (d + 4))) (F j)

def exampleNumbering (k : ℕ) : ℝ := if k = 0 then 4 else if k = 1 then 3 else 1

def fourPair (k : Fin 6) : ℕ × ℕ := ![(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)] k

/-- A four-taxon UPGMA certificate: two disjoint pairs have equal strictly
minimal distance; every cross pair is farther. Any tie choice merges both. -/
def FourUPGMACertificate (D : ℕ → ℕ → ℝ) (a b c d : ℕ) : Prop :=
  D a b = D c d ∧ D a b < D a c ∧ D a b < D a d ∧
    D a b < D b c ∧ D a b < D b d

end

end CladeSummary
