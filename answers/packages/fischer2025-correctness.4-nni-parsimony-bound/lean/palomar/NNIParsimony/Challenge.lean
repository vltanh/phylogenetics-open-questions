import Mathlib

set_option autoImplicit false

noncomputable section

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

/-- Literal positions in the complete list of binary leaf assignments. -/
abbrev CharacterIndex (t : BTree) := Fin (outcomes t).length

/-- Actual recursively evaluated Fitch score of the indexed leaf assignment. -/
def characterScore (t : BTree) (i : CharacterIndex t) : ℕ :=
  ((outcomes t).get i).score

/-- The complete score generating polynomial; equal outcomes keep multiplicity. -/
def scoreGenerating (t : BTree) : Poly :=
  ∑ i : CharacterIndex t, Polynomial.X ^ characterScore t i

/-- Functional form of equality of the two finite score histograms. -/
def ScoreEquidistributed {α : Type*} [Fintype α] (f g : α → ℕ) : Prop :=
  ∀ h : ℕ → ℝ, (∑ i, h (f i)) = ∑ i, h (g i)

noncomputable def cumulativeGap {α : Type*} [Fintype α] (f g : α → ℕ) (k : ℕ) : ℝ :=
  ∑ i, if f i ≤ k then (g i : ℝ) - (f i : ℝ) else 0

def thresholdCrossings {α : Type*} [Fintype α] (f g : α → ℕ) (k : ℕ) : Finset α :=
  Finset.univ.filter (fun i => f i ≤ k ∧ k < g i)

noncomputable def weightedGap {α : Type*} [Fintype α] (f g : α → ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ i, w (f i) * ((g i : ℝ) - (f i : ℝ))

def spineOutcomes : List BTree → Shade → List Outcome
  | [], s => [⟨s, 0⟩]
  | b :: bs, s => (outcomes b).flatMap fun a =>
      (spineOutcomes bs s).map (joinOutcome a)

def endpointGenerating (bs : List BTree) (s t : Shade) : Poly :=
  ((spineOutcomes bs t).map fun o =>
    Polynomial.X ^ (joinOutcome ⟨s, 0⟩ o).score).sum

/-- Each literal assignment contributes +1 for equal endpoint states and -1
for different endpoint states, at its actual Fitch-score exponent. -/
def endpointCorrelation (bs : List BTree) : Poly :=
  endpointGenerating bs .zero .zero + endpointGenerating bs .one .one -
  endpointGenerating bs .zero .one - endpointGenerating bs .one .zero

def correlationSizes (bs : List BTree) : List ℕ :=
  bs.map (fun b => b.leaves - 1)

def separatedSpan (ns : List ℕ) : ℕ := ns.sum + ns.length - 1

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

/-- Path coefficient formula (eq:pathcoeff). Deliberate Challenge placeholder. -/
theorem path_coeff (n j : ℕ) : (pathPoly n).coeff j = pathCoeff n j := by
  sorry

/-- Consecutive path coefficients (eq:ratio). Deliberate Challenge placeholder. -/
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

/-- Exact-score coefficient difference (eq:coefficientgap). Deliberate Challenge placeholder. -/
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

/-- Cumulative telescoping identity (eq:cumulative). Deliberate Challenge placeholder. -/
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

/-- Lemma 5.1: actual complete score distribution. Deliberate Challenge placeholder. -/
theorem tree_score_generating (t : BTree) :
    scoreGenerating t = 2 * fibPoly t.leaves + 2 * X * fibPoly (t.leaves - 1) := by
  sorry

/-- Lemma 5.1: every score statistic is shape independent. Deliberate Challenge placeholder. -/
theorem tree_score_equidistributed (t u : BTree) (hn : t.leaves = u.leaves)
    (e : CharacterIndex t ≃ CharacterIndex u) :
    ScoreEquidistributed (characterScore t) (fun i => characterScore u (e i)) := by
  sorry

/-- Lemma 5.2: quantitative finite cutoff rearrangement. Deliberate Challenge placeholder. -/
theorem finite_cumulative_gap_bound {α : Type*} [Fintype α] (f g : α → ℕ)
    (h : ScoreEquidistributed f g) (k : ℕ) :
    ((thresholdCrossings f g k).card : ℝ) ≤ cumulativeGap f g k := by
  sorry

/-- Lemma 5.2: finite cutoff equality characterization. Deliberate Challenge placeholder. -/
theorem finite_cumulative_eq_zero_iff {α : Type*} [Fintype α] (f g : α → ℕ)
    (h : ScoreEquidistributed f g) (k : ℕ) :
    cumulativeGap f g k = 0 ↔ ∀ i, f i ≤ k ↔ g i ≤ k := by
  sorry

/-- Theorem 1.3: quantitative global cumulative bound. Deliberate Challenge placeholder. -/
theorem global_cumulative_gap_bound (t u : BTree) (hn : t.leaves = u.leaves)
    (e : CharacterIndex t ≃ CharacterIndex u) (k : ℕ) :
    ((thresholdCrossings (characterScore t) (fun i => characterScore u (e i)) k).card : ℝ) ≤
      cumulativeGap (characterScore t) (fun i => characterScore u (e i)) k := by
  sorry

/-- Theorem 1.3: global weak cumulative correctness. Deliberate Challenge placeholder. -/
theorem global_cumulative_nonnegative (t u : BTree) (hn : t.leaves = u.leaves)
    (e : CharacterIndex t ≃ CharacterIndex u) (k : ℕ) :
    0 ≤ cumulativeGap (characterScore t) (fun i => characterScore u (e i)) k := by
  sorry

/-- Theorem 1.3: exact global cumulative equality criterion. Deliberate Challenge placeholder. -/
theorem global_cumulative_eq_zero_iff (t u : BTree) (hn : t.leaves = u.leaves)
    (e : CharacterIndex t ≃ CharacterIndex u) (k : ℕ) :
    cumulativeGap (characterScore t) (fun i => characterScore u (e i)) k = 0 ↔
      ∀ i, characterScore t i ≤ k ↔ characterScore u (e i) ≤ k := by
  sorry

/-- Theorem 1.4 proof: decomposition into cutoff weights. Deliberate Challenge placeholder. -/
theorem weight_layer_decomposition (w : ℕ → ℝ) (m a : ℕ) (ha : a ≤ m) :
    w a = w m + ∑ k ∈ Finset.range m, if a ≤ k then w k - w (k + 1) else 0 := by
  sorry

/-- Weighted gap decomposition (eq:weighted). Deliberate Challenge placeholder. -/
theorem finite_weighted_decomposition {α : Type*} [Fintype α] (f g : α → ℕ)
    (h : ScoreEquidistributed f g) (w : ℕ → ℝ) (m : ℕ) (hf : ∀ i, f i ≤ m) :
    weightedGap f g w =
      ∑ k ∈ Finset.range m, (w k - w (k + 1)) * cumulativeGap f g k := by
  sorry

/-- Theorem 1.4: global nonincreasing-weight correctness. Deliberate Challenge placeholder. -/
theorem global_weighted_nonnegative (t u : BTree) (hn : t.leaves = u.leaves)
    (e : CharacterIndex t ≃ CharacterIndex u) (w : ℕ → ℝ) (hw : Antitone w) :
    0 ≤ weightedGap (characterScore t) (fun i => characterScore u (e i)) w := by
  sorry

/-- Theorem 1.4: equality at all positive weight drops. Deliberate Challenge placeholder. -/
theorem global_weighted_eq_zero_iff (t u : BTree) (hn : t.leaves = u.leaves)
    (e : CharacterIndex t ≃ CharacterIndex u) (w : ℕ → ℝ) (hw : Antitone w) :
    weightedGap (characterScore t) (fun i => characterScore u (e i)) w = 0 ↔
      ∀ k < t.leaves, w (k + 1) < w k →
        ∀ i, characterScore t i ≤ k ↔ characterScore u (e i) ≤ k := by
  sorry

/-- Lemma 6.1: actual endpoint-conditioned Fitch profiles. Deliberate Challenge placeholder. -/
theorem spine_profile_difference (bs : List BTree) :
    (profile (spineOutcomes bs .zero)).zero -
        (profile (spineOutcomes bs .one)).zero = forestPoly (correlationSizes bs) ∧
    (profile (spineOutcomes bs .zero)).one -
        (profile (spineOutcomes bs .one)).one = -forestPoly (correlationSizes bs) ∧
    (profile (spineOutcomes bs .zero)).both -
        (profile (spineOutcomes bs .one)).both = 0 := by
  sorry

/-- Lemma 6.1: signed endpoint generating function. Deliberate Challenge placeholder. -/
theorem endpoint_correlation_formula (bs : List BTree) :
    endpointCorrelation bs = 2 * (1 - X) * forestPoly (correlationSizes bs) := by
  sorry

/-- Lemma 6.1: exact cumulative two-leaf statistic. Deliberate Challenge placeholder. -/
theorem endpoint_cumulative_formula (bs : List BTree) (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), (endpointCorrelation bs).coeff j) =
      2 * (forestPoly (correlationSizes bs)).coeff k := by
  sorry

/-- Lemma 6.2: path separator identity. Deliberate Challenge placeholder. -/
theorem path_separator (a b : ℕ) :
    pathPoly (a + b + 1) = pathPoly a * pathPoly b +
      2 * X * (pathPoly (a - 1) * pathPoly (b - 1)) := by
  sorry

/-- Lemma 6.2: coefficientwise domination by one path. Deliberate Challenge placeholder. -/
theorem forest_separated_upper (ns : List ℕ) (k : ℕ) :
    (forestPoly ns).coeff k ≤ (pathPoly (separatedSpan ns)).coeff k := by
  sorry

/-- Lemma 6.2: strict coefficient domination at the cutoff. Deliberate Challenge placeholder. -/
theorem forest_separated_strict (a b : ℕ) (ns : List ℕ) (k : ℕ)
    (hk : 1 ≤ k) (hn : 2 * k ≤ separatedSpan (a :: b :: ns)) :
    (forestPoly (a :: b :: ns)).coeff k <
      (pathPoly (separatedSpan (a :: b :: ns))).coeff k := by
  sorry

/-- Theorem 6.3: universal upper bound for the two-leaf statistic. Deliberate Challenge placeholder. -/
theorem endpoint_cumulative_upper (bs : List BTree) (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), (endpointCorrelation bs).coeff j) ≤
      2 * (pathPoly (separatedSpan (correlationSizes bs))).coeff k := by
  sorry

/-- Theorem 6.3: exact leaf-count correspondence. Deliberate Challenge placeholder. -/
theorem correlation_span_leaves (bs : List BTree) (hbs : bs ≠ []) :
    separatedSpan (correlationSizes bs) + 3 = 2 + (bs.map BTree.leaves).sum := by
  sorry

/-- Theorem 6.3: cherry recognition at n >= 2k+3. Deliberate Challenge placeholder. -/
theorem endpoint_cherry_leaf_threshold (bs : List BTree) (hbs : bs ≠ [])
    (k : ℕ) (hk : 1 ≤ k) (hn : 2 * k + 3 ≤ 2 + (bs.map BTree.leaves).sum) :
    (∑ j ∈ Finset.range (k + 1), (endpointCorrelation bs).coeff j) =
        2 * (pathPoly ((bs.map BTree.leaves).sum - 1)).coeff k ↔
      bs.length = 1 := by
  sorry

/-- Theorem 6.3: noncherry tie family has n=2k+2 leaves. Deliberate Challenge placeholder. -/
theorem endpoint_sharp_family_size (j : ℕ) :
    2 + ([cherry, caterpillar (2 * j + 1)].map BTree.leaves).sum =
      2 * (j + 2) + 2 := by
  sorry

/-- Theorem 6.3: explicit noncherry ties at the boundary. Deliberate Challenge placeholder. -/
theorem endpoint_sharp_family_tie (j : ℕ) :
    (∑ k ∈ Finset.range (j + 3),
      (endpointCorrelation [cherry, caterpillar (2 * j + 1)]).coeff k) =
      2 * (pathPoly (2 * j + 3)).coeff (j + 2) := by
  sorry

end NNIParsimonyChallenge

end
