import Mathlib

set_option autoImplicit false

-- BEGIN SHARED DEFINITIONS
namespace NNIParsimony

abbrev Poly := Polynomial ℤ

/-- The independence polynomial of a path, with activity `2*X`. -/
def pathPoly : ℕ → Poly
  | 0 => 1
  | 1 => 1 + 2 * Polynomial.X
  | n + 2 => pathPoly (n + 1) + 2 * Polynomial.X * pathPoly n

def pathCoeff (n j : ℕ) : ℤ :=
  (2 : ℤ) ^ j * ((n + 1 - j).choose j : ℤ)

def coeffGap (p : Poly) (j : ℕ) : ℤ := p.coeff (j + 1) - p.coeff j

def forestPoly : List ℕ → Poly
  | [] => 1
  | n :: ns => pathPoly n * forestPoly ns

def fibPoly : ℕ → Poly
  | 0 => 0
  | 1 => 1
  | n + 2 => pathPoly n

inductive Shade where
  | zero | one | both
  deriving DecidableEq, Fintype, Repr

def fitchShade : Shade → Shade → Shade
  | .zero, .zero => .zero
  | .one, .one => .one
  | .zero, .one => .both
  | .one, .zero => .both
  | .both, b => b
  | a, .both => a

def fitchBump : Shade → Shade → ℕ
  | .zero, .one => 1
  | .one, .zero => 1
  | _, _ => 0

structure Outcome where
  shade : Shade
  score : ℕ
  deriving DecidableEq, Repr

def joinOutcome (a b : Outcome) : Outcome :=
  ⟨fitchShade a.shade b.shade, a.score + b.score + fitchBump a.shade b.shade⟩

inductive BTree where
  | leaf
  | fork (left right : BTree)
  deriving DecidableEq, Repr

def BTree.leaves : BTree → ℕ
  | .leaf => 1
  | .fork l r => l.leaves + r.leaves

/-- One occurrence per binary leaf character; equal outcomes retain multiplicity. -/
def outcomes : BTree → List Outcome
  | .leaf => [⟨.zero, 0⟩, ⟨.one, 0⟩]
  | .fork l r => (outcomes l).flatMap fun a => (outcomes r).map (joinOutcome a)

@[ext] structure Profile where
  zero : Poly
  one : Poly
  both : Poly

def emptyProfile : Profile := ⟨0, 0, 0⟩

def plusProfile (a b : Profile) : Profile :=
  ⟨a.zero + b.zero, a.one + b.one, a.both + b.both⟩

def atomProfile (o : Outcome) : Profile :=
  match o.shade with
  | .zero => ⟨Polynomial.X ^ o.score, 0, 0⟩
  | .one => ⟨0, Polynomial.X ^ o.score, 0⟩
  | .both => ⟨0, 0, Polynomial.X ^ o.score⟩

def profile : List Outcome → Profile
  | [] => emptyProfile
  | o :: os => plusProfile (atomProfile o) (profile os)

def mixProfile (a b : Profile) : Profile :=
  ⟨a.zero * b.zero + a.zero * b.both + a.both * b.zero,
   a.one * b.one + a.one * b.both + a.both * b.one,
   Polynomial.X * (a.zero * b.one + a.one * b.zero) + a.both * b.both⟩

def rawGap (a b c d : Outcome) : Poly :=
  let old := joinOutcome (joinOutcome a b) (joinOutcome c d)
  let new := joinOutcome (joinOutcome a c) (joinOutcome b d)
  Polynomial.C ((new.score : ℤ) - (old.score : ℤ)) * Polynomial.X ^ old.score

def quadForm (a b c d : Profile) : Poly :=
  Polynomial.X * (a.zero * b.zero * c.one * d.one +
                  a.one * b.one * c.zero * d.zero) -
  Polynomial.X ^ 2 * (a.zero * b.one * c.zero * d.one +
                      a.one * b.zero * c.one * d.zero)

def sumFour (f : Outcome → Outcome → Outcome → Outcome → Poly)
    (as bs cs ds : List Outcome) : Poly :=
  (as.map fun a => (bs.map fun b => (cs.map fun c => (ds.map fun d =>
    f a b c d).sum).sum).sum).sum

/-- Coefficient k is the actual total Fitch-score difference on A_k of the old tree. -/
def nniGap (a b c d : BTree) : Poly :=
  sumFour rawGap (outcomes a) (outcomes b) (outcomes c) (outcomes d)

def pathSizes (a b c d : BTree) : List ℕ :=
  [a.leaves - 2, b.leaves - 2, c.leaves - 2, d.leaves - 2]

def singletonBranches (a b c d : BTree) : ℕ :=
  (if a.leaves = 1 then 1 else 0) + (if b.leaves = 1 then 1 else 0) +
  (if c.leaves = 1 then 1 else 0) + (if d.leaves = 1 then 1 else 0)

def caterpillar : ℕ → BTree
  | 0 => .leaf
  | n + 1 => .fork .leaf (caterpillar n)

def cherry : BTree := .fork .leaf .leaf

end NNIParsimony
-- END SHARED DEFINITIONS

namespace NNIParsimonyChallenge
open NNIParsimony Polynomial

/-- Lemma 2.1: actual rooted tree profiles. Deliberate Challenge placeholder. -/
theorem tree_profile (t : BTree) : profile (outcomes t) =
    ⟨fibPoly t.leaves, fibPoly t.leaves, 2 * X * fibPoly (t.leaves - 1)⟩ := by
  sorry

/-- Lemma 2.1: singleton polynomial is a path polynomial. Deliberate Challenge placeholder. -/
theorem fib_as_path (n : ℕ) (hn : 0 < n) : fibPoly n = pathPoly (n - 2) := by
  sorry

/-- Equation (3): explicit path coefficients. Deliberate Challenge placeholder. -/
theorem path_coeff (n j : ℕ) : (pathPoly n).coeff j = pathCoeff n j := by
  sorry

/-- Equation (6): consecutive path coefficients. Deliberate Challenge placeholder. -/
theorem path_ratio (n j : ℕ) (h : 2 * j ≤ n) :
    ((j + 1 : ℕ) : ℤ) * ((n - j + 1 : ℕ) : ℤ) * pathCoeff n (j + 1) =
      2 * ((n - 2*j + 1 : ℕ) : ℤ) * ((n - 2*j : ℕ) : ℤ) * pathCoeff n j := by
  sorry

/-- Lemma 3.1: strict path growth. Deliberate Challenge placeholder. -/
theorem path_coeff_increasing (n j : ℕ) (h : 3*j + 1 ≤ n) :
    (pathPoly n).coeff j < (pathPoly n).coeff (j + 1) := by
  sorry

/-- Lemma 3.1: negative boundary. Deliberate Challenge placeholder. -/
theorem path_coeff_boundary_decreasing (j : ℕ) :
    (pathPoly (3*j)).coeff (j + 1) < (pathPoly (3*j)).coeff j := by
  sorry

/-- Lemma 3.2: path joining identity. Deliberate Challenge placeholder. -/
theorem path_join (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    pathPoly a * pathPoly b = pathPoly (a + b) +
      4 * X ^ 2 * pathPoly (a - 2) * pathPoly (b - 2) := by
  sorry

/-- Theorem 3.3: general path-forest lower bound. Deliberate Challenge placeholder. -/
theorem forest_gap_lower (ns : List ℕ) (j : ℕ) (hn : 3 * j + 1 ≤ ns.sum) :
    coeffGap (pathPoly ns.sum) j ≤ coeffGap (forestPoly ns) j := by
  sorry

/-- Theorem 3.3: strict coefficient growth. Deliberate Challenge placeholder. -/
theorem forest_coeff_increasing (ns : List ℕ) (j : ℕ) (hn : 3 * j + 1 ≤ ns.sum) :
    (forestPoly ns).coeff j < (forestPoly ns).coeff (j + 1) := by
  sorry

/-- Lemma 2.2: actual NNI generating identity. Deliberate Challenge placeholder. -/
theorem nni_gap_paths (a b c d : BTree) :
    nniGap a b c d = 2 * (X - X ^ 2) * forestPoly (pathSizes a b c d) := by
  sorry

/-- Equation (5): exact-score coefficient difference. Deliberate Challenge placeholder. -/
theorem nni_gap_coefficient (a b c d : BTree) (j : ℕ) :
    (nniGap a b c d).coeff (j + 2) =
      2 * coeffGap (forestPoly (pathSizes a b c d)) j := by
  sorry

/-- Theorem 1.1: unrestricted k=1 case. Deliberate Challenge placeholder. -/
theorem nni_gap_one (a b c d : BTree) : (nniGap a b c d).coeff 1 = 2 := by
  sorry

/-- Theorem 1.1: sharp uniform sufficient threshold. Deliberate Challenge placeholder. -/
theorem nni_positive (a b c d : BTree) (k : ℕ) (hk : 2 ≤ k)
    (hn : 3 * k + 3 ≤ a.leaves + b.leaves + c.leaves + d.leaves) :
    0 < (nniGap a b c d).coeff k := by
  sorry

/-- Theorem 1.1: edge-specific singleton improvement. Deliberate Challenge placeholder. -/
theorem nni_positive_with_singletons (a b c d : BTree) (k : ℕ) (hk : 2 ≤ k)
    (hn : 3 * k + 3 ≤ a.leaves + b.leaves + c.leaves + d.leaves +
      singletonBranches a b c d) :
    0 < (nniGap a b c d).coeff k := by
  sorry

/-- Theorem 1.1: counterexample has n=3k+2 leaves. Deliberate Challenge placeholder. -/
theorem sharp_family_size (j : ℕ) :
    cherry.leaves + cherry.leaves + cherry.leaves + (caterpillar (3 * j + 1)).leaves =
      3 * (j + 2) + 2 := by
  sorry

/-- Theorem 1.1: explicit family has a better neighbor. Deliberate Challenge placeholder. -/
theorem sharp_family_negative (j : ℕ) :
    (nniGap cherry cherry cherry (caterpillar (3 * j + 1))).coeff (j + 2) < 0 := by
  sorry

/-- Lemma 4.1: support of one path. Deliberate Challenge placeholder. -/
theorem path_support (n j : ℕ) :
    0 < (pathPoly n).coeff j ↔ j ≤ (n + 1) / 2 := by
  sorry

/-- Lemma 4.1: exact support of any path forest. Deliberate Challenge placeholder. -/
theorem forest_support (ns : List ℕ) (j : ℕ) :
    0 < (forestPoly ns).coeff j ↔
      j ≤ (ns.map (fun n => (n + 1) / 2)).sum := by
  sorry

/-- Equation (9): cumulative telescoping identity. Deliberate Challenge placeholder. -/
theorem nni_cumulative_gap (a b c d : BTree) (j : ℕ) :
    (∑ k ∈ Finset.range (j + 2), (nniGap a b c d).coeff k) =
      2 * (forestPoly (pathSizes a b c d)).coeff j := by
  sorry

/-- Theorem 1.2: every cumulative gap is nonnegative. Deliberate Challenge placeholder. -/
theorem nni_cumulative_nonnegative (a b c d : BTree) (j : ℕ) :
    0 ≤ ∑ k ∈ Finset.range (j + 2), (nniGap a b c d).coeff k := by
  sorry

/-- Theorem 1.2: complete strictness criterion. Deliberate Challenge placeholder. -/
theorem nni_cumulative_criterion (a b c d : BTree) (j : ℕ) :
    0 < (∑ k ∈ Finset.range (j + 2), (nniGap a b c d).coeff k) ↔
      j ≤ (a.leaves - 1) / 2 + (b.leaves - 1) / 2 +
        (c.leaves - 1) / 2 + (d.leaves - 1) / 2 := by
  sorry

/-- Theorem 1.2: complete tie criterion. Deliberate Challenge placeholder. -/
theorem nni_cumulative_tie_iff (a b c d : BTree) (j : ℕ) :
    (∑ k ∈ Finset.range (j + 2), (nniGap a b c d).coeff k) = 0 ↔
      (a.leaves - 1) / 2 + (b.leaves - 1) / 2 +
        (c.leaves - 1) / 2 + (d.leaves - 1) / 2 < j := by
  sorry

/-- Theorem 1.2: sharp uniform cumulative cutoff. Deliberate Challenge placeholder. -/
theorem nni_cumulative_positive (a b c d : BTree) (k : ℕ) (hk : 1 ≤ k)
    (hn : 2 * k + 5 ≤ a.leaves + b.leaves + c.leaves + d.leaves) :
    0 < ∑ j ∈ Finset.range (k + 1), (nniGap a b c d).coeff j := by
  sorry

/-- Theorem 1.2: unrestricted k=1 cumulative gap. Deliberate Challenge placeholder. -/
theorem nni_cumulative_one (a b c d : BTree) :
    (∑ k ∈ Finset.range 2, (nniGap a b c d).coeff k) = 2 := by
  sorry

/-- Theorem 1.2: tie example has n=2k+4 leaves. Deliberate Challenge placeholder. -/
theorem cumulative_sharp_family_size (j : ℕ) :
    cherry.leaves + cherry.leaves + cherry.leaves +
      (caterpillar (2 * j + 1)).leaves = 2 * (j + 2) + 4 := by
  sorry

/-- Theorem 1.2: explicit cumulative tie family. Deliberate Challenge placeholder. -/
theorem cumulative_sharp_family_tie (j : ℕ) :
    (∑ k ∈ Finset.range (j + 3),
      (nniGap cherry cherry cherry (caterpillar (2 * j + 1))).coeff k) = 0 := by
  sorry

end NNIParsimonyChallenge
