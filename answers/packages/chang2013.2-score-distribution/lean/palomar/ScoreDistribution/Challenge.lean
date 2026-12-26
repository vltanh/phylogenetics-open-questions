import Mathlib

-- BEGIN SHARED DEFINITIONS
namespace ScoreDistribution
open scoped BigOperators

inductive Tree where
  | leaf : ℕ → Tree
  | fork : Tree → Tree → Tree
  deriving DecidableEq

def leaves : Tree → Finset ℕ
  | .leaf a => {a}
  | .fork l r => leaves l ∪ leaves r

def WellFormed : Tree → Prop
  | .leaf _ => True
  | .fork l r => WellFormed l ∧ WellFormed r ∧ Disjoint (leaves l) (leaves r)

def Canonical : Tree → Prop
  | .leaf _ => True
  | .fork l r => Canonical l ∧ Canonical r ∧ Disjoint (leaves l) (leaves r) ∧
      (leaves l).min < (leaves r).min

def height : Tree → ℕ
  | .leaf _ => 0
  | .fork l r => max (height l) (height r) + 1

def lca : Tree → Finset ℕ → List Bool
  | .leaf _, _ => []
  | .fork l r, A =>
      if A ⊆ leaves l then false :: lca l A
      else if A ⊆ leaves r then true :: lca r A else []

def clusters : Tree → List (Finset ℕ)
  | .leaf a => [{a}]
  | .fork l r => (leaves l ∪ leaves r) :: (clusters l ++ clusters r)

def properClusters : Tree → List (Finset ℕ)
  | .leaf _ => []
  | .fork l r => clusters l ++ clusters r

def bit (P : Prop) [Decidable P] : ℤ := if P then 1 else 0

abbrev GeneFork := Finset ℕ × Finset ℕ
abbrev Profile := List GeneFork

def parentSupport (p : GeneFork) : Finset ℕ := p.1 ∪ p.2

def ValidFork (p : GeneFork) : Prop := p.1.Nonempty ∧ p.2.Nonempty

def ValidProfile (F : Profile) : Prop := ∀ p ∈ F, ValidFork p

def Present (F : Profile) (C : Finset ℕ) : Prop := ∀ p ∈ F, parentSupport p ⊆ C

def geneForks : Tree → Profile
  | .leaf _ => []
  | .fork l r => (leaves l, leaves r) :: (geneForks l ++ geneForks r)

def geneProfile (genes : List Tree) : Profile := genes.flatMap geneForks

def sep (A B : Finset ℕ) (p : GeneFork) : Prop :=
  (p.1 ⊆ A ∧ p.2 ⊆ B) ∨ (p.1 ⊆ B ∧ p.2 ⊆ A)

instance (A B : Finset ℕ) (p : GeneFork) : Decidable (sep A B p) :=
  inferInstanceAs (Decidable ((p.1 ⊆ A ∧ p.2 ⊆ B) ∨ (p.1 ⊆ B ∧ p.2 ⊆ A)))

/-- One gene edge crossing the boundary of C for each qualifying child. -/
def crossing (C : Finset ℕ) (p : GeneFork) : ℤ :=
  bit (p.1 ⊆ C ∧ ¬parentSupport p ⊆ C) +
  bit (p.2 ⊆ C ∧ ¬parentSupport p ⊆ C)

/-- A signed expression which is a nonnegative integer on disjoint child clades. -/
def rootDup (A B : Finset ℕ) (p : GeneFork) : ℤ :=
  bit (parentSupport p ⊆ A ∪ B) - bit (parentSupport p ⊆ A) -
    bit (parentSupport p ⊆ B) - bit (sep A B p)

def rootLoss (A B : Finset ℕ) (p : GeneFork) : ℤ :=
  crossing A p + crossing B p - 2 * bit (sep A B p)

def localDup (A B : Finset ℕ) (F : Profile) : ℤ :=
  (F.map (rootDup A B)).sum

def localLoss (A B : Finset ℕ) (F : Profile) : ℤ :=
  (F.map (rootLoss A B)).sum

def leafDup (a : ℕ) (F : Profile) : ℤ :=
  (F.map fun p => bit (parentSupport p ⊆ {a})).sum

def specs : Tree → GeneFork → ℤ
  | .leaf _, _ => 0
  | .fork l r, p => bit (sep (leaves l) (leaves r) p) + specs l p + specs r p

def dupSigned : Tree → GeneFork → ℤ
  | .leaf a, p => bit (parentSupport p ⊆ {a})
  | .fork l r, p => rootDup (leaves l) (leaves r) p + dupSigned l p + dupSigned r p

def lossSigned : Tree → GeneFork → ℤ
  | .leaf _, _ => 0
  | .fork l r, p => rootLoss (leaves l) (leaves r) p + lossSigned l p + lossSigned r p

def lcaDup (t : Tree) (p : GeneFork) : ℤ :=
  bit (lca t (parentSupport p) = lca t p.1 ∨
    lca t (parentSupport p) = lca t p.2)

def lcaLoss (t : Tree) (p : GeneFork) : ℤ :=
  ((lca t p.1).length : ℤ) + ((lca t p.2).length : ℤ) -
    2 * ((lca t (parentSupport p)).length : ℤ) - 2 * (1 - lcaDup t p)

/-- Actual nonnegative exponents used by the subset dynamic program. -/
def score (F : Profile) : Tree → ℕ × ℕ
  | .leaf a => ((leafDup a F).toNat, 0)
  | .fork l r =>
      ((localDup (leaves l) (leaves r) F).toNat + (score F l).1 + (score F r).1,
       (localLoss (leaves l) (leaves r) F).toNat + (score F l).2 + (score F r).2)

/-- Each unordered split occurs once, with the smaller minimum on the left. -/
def splits (C : Finset ℕ) : Finset (Finset ℕ) :=
  C.powerset.filter fun A => A.Nonempty ∧ (C \ A).Nonempty ∧ A.min < (C \ A).min

def trees : ℕ → Finset ℕ → Finset Tree
  | 0, C => if C.card = 1 then C.image Tree.leaf else ∅
  | k+1, C => if C.card = 1 then C.image Tree.leaf else
      (splits C).biUnion fun A =>
        ((trees k A).product (trees k (C \ A))).image fun p => .fork p.1 p.2

/-- A commutative-semiring inside recurrence; polynomial specialization gives histograms. -/
def inside {R : Type*} [CommSemiring R] (tip : ℕ → R)
    (join : Finset ℕ → Finset ℕ → R) : ℕ → Finset ℕ → R
  | 0, C => if C.card = 1 then ∑ a ∈ C, tip a else 0
  | k+1, C => if C.card = 1 then ∑ a ∈ C, tip a else
      ∑ A ∈ splits C, join A (C \ A) * inside tip join k A * inside tip join k (C \ A)

def treeWeight {R : Type*} [CommSemiring R] (tip : ℕ → R)
    (join : Finset ℕ → Finset ℕ → R) : Tree → R
  | .leaf a => tip a
  | .fork l r => join (leaves l) (leaves r) * treeWeight tip join l * treeWeight tip join r

def tipWeight {R : Type*} [CommSemiring R] (F : Profile) (x : R) (a : ℕ) : R :=
  x ^ (leafDup a F).toNat

def joinWeight {R : Type*} [CommSemiring R] (F : Profile) (x y : R)
    (A B : Finset ℕ) : R :=
  x ^ (localDup A B F).toNat * y ^ (localLoss A B F).toNat

end ScoreDistribution
-- END SHARED DEFINITIONS

namespace ScoreDistributionChallenge
open ScoreDistribution
open scoped BigOperators

theorem geneProfile_valid (genes : List Tree) : ValidProfile (geneProfile genes) := by
  sorry

theorem geneProfile_present (genes : List Tree) (C : Finset ℕ)
    (h : ∀ g ∈ genes, leaves g ⊆ C) : Present (geneProfile genes) C := by
  sorry

theorem lca_depth (t : Tree) (ht : WellFormed t) (U : Finset ℕ)
    (hne : U.Nonempty) (hU : U ⊆ leaves t) :
    ((lca t U).length : ℤ) =
      ((properClusters t).map fun C => bit (U ⊆ C)).sum := by
  sorry

theorem specs_lca (t : Tree) (ht : WellFormed t) (p : GeneFork)
    (hp : ValidFork p) (hin : parentSupport p ⊆ leaves t) :
    specs t p = 1 - lcaDup t p := by
  sorry

theorem duplication_bridge (t : Tree) (ht : WellFormed t) (p : GeneFork)
    (hp : ValidFork p) (hin : parentSupport p ⊆ leaves t) :
    dupSigned t p = lcaDup t p := by
  sorry

theorem loss_bridge (t : Tree) (ht : WellFormed t) (p : GeneFork)
    (hp : ValidFork p) (hin : parentSupport p ⊆ leaves t) :
    lossSigned t p = lcaLoss t p := by
  sorry

theorem local_pair_nonneg (A B : Finset ℕ) (hd : Disjoint A B)
    (p : GeneFork) (hp : ValidFork p) : 0 ≤ rootDup A B p ∧ 0 ≤ rootLoss A B p := by
  sorry

theorem score_lca (t : Tree) (ht : WellFormed t) (F : Profile)
    (hF : ValidProfile F) (hin : Present F (leaves t)) :
    ((score F t).1 : ℤ) = (F.map (lcaDup t)).sum ∧
    ((score F t).2 : ℤ) = (F.map (lcaLoss t)).sum := by
  sorry

theorem canonical_height_lt (t : Tree) (ht : Canonical t) : height t < (leaves t).card := by
  sorry

theorem all_species_trees (C : Finset ℕ) (t : Tree) :
    t ∈ trees C.card C ↔ Canonical t ∧ leaves t = C := by
  sorry

theorem inside_eq_sum {R : Type*} [CommSemiring R] (tip : ℕ → R)
    (join : Finset ℕ → Finset ℕ → R) (k : ℕ) (C : Finset ℕ) :
    inside tip join k C = ∑ t ∈ trees k C, treeWeight tip join t := by
  sorry

theorem subset_recurrence {R : Type*} [CommSemiring R] (tip : ℕ → R)
    (join : Finset ℕ → Finset ℕ → R) (C : Finset ℕ) (hC : C.Nonempty)
    (hsize : C.card ≠ 1) :
    inside tip join C.card C =
      ∑ A ∈ splits C, join A (C \ A) * inside tip join A.card A *
        inside tip join (C \ A).card (C \ A) := by
  sorry

theorem weight_monomial {R : Type*} [CommSemiring R] (F : Profile) (x y : R) (t : Tree) :
    treeWeight (tipWeight F x) (joinWeight F x y) t = x ^ (score F t).1 * y ^ (score F t).2 := by
  sorry

theorem forest_distribution {R : Type*} [CommSemiring R] (genes : List Tree)
    (C : Finset ℕ) (h : ∀ g ∈ genes, leaves g ⊆ C) (x y : R) :
    inside (tipWeight (geneProfile genes) x) (joinWeight (geneProfile genes) x y) C.card C =
      ∑ t ∈ trees C.card C,
        x ^ (((geneProfile genes).map (lcaDup t)).sum).toNat *
        y ^ (((geneProfile genes).map (lcaLoss t)).sum).toNat := by
  sorry

end ScoreDistributionChallenge
