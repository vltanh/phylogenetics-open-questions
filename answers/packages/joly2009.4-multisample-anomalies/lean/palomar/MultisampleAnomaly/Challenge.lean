import Mathlib

-- BEGIN SHARED DEFINITIONS

/-! Computable sparse polynomial certificates.
A monomial is a list of variable indices; repetition denotes a power.
This representation does not use the noncomputable operations of MvPolynomial.
The soundness lemma does not require sorted monomials: it groups identical lists.
-/
namespace MultisampleAnomaly

abbrev Poly := List (List ℕ × ℚ)

def coeff (p : Poly) (m : List ℕ) : ℚ :=
  (p.map fun t => if t.1 = m then t.2 else 0).sum

def support (p : Poly) : Finset (List ℕ) :=
  (p.map Prod.fst).toFinset

noncomputable def monomial (m : List ℕ) (x : ℕ → ℝ) : ℝ :=
  (m.map x).prod

noncomputable def peval (p : Poly) (x : ℕ → ℝ) : ℝ :=
  (p.map fun t => (t.2 : ℝ) * monomial t.1 x).sum

def samePoly (p q : Poly) : Prop :=
  ∀ m ∈ support p ∪ support q, coeff p m = coeff q m

instance (p q : Poly) : Decidable (samePoly p q) := by
  unfold samePoly
  infer_instance

end MultisampleAnomaly


/-!
Finite Kingman merger histories for the sampling schemes (1,1,1) and (2,1,1).
Copy labels 0,1 belong to A; label 2 belongs to B and label 3 to C. The first
shared population of copies 0,1 is the terminal A population, not a speciation.
The common terminal-species cost is omitted in candidate comparisons.
-/
namespace MultisampleAnomaly

inductive Tree where
  | leaf : ℕ → Tree
  | fork : Tree → Tree → Tree
  deriving DecidableEq, Repr, Inhabited

open Tree

def mask : Tree → ℕ
  | leaf i => 2 ^ i
  | fork a b => mask a ||| mask b

def purePieces (g : Tree) (A : ℕ) : ℕ :=
  if mask g &&& A == mask g then 1 else
  match g with
  | leaf _ => 0
  | fork a b => purePieces a A + purePieces b A

inductive Candidate where
  | ab | bc | ac
  deriving DecidableEq, Repr, Inhabited

def cluster : Candidate → ℕ
  | .ab => 7
  | .bc => 12
  | .ac => 11

def cost (g : Tree) (t : Candidate) : ℕ := purePieces g (cluster t) - 1

abbrev Forest := List Tree
abbrev ForestDist := List (Forest × Poly)
abbrev GeneDist := List (Tree × Poly)

def pscale (c : ℚ) (p : Poly) : Poly := p.map fun t => (t.1, c * t.2)

def pmul (p q : Poly) : Poly :=
  p.flatMap fun a => q.map fun b => (a.1 ++ b.1, a.2 * b.2)

def rate (k : ℕ) : ℕ := k * (k - 1) / 2

def mergeChoices (f : Forest) : List Forest :=
  (List.range f.length).flatMap fun i =>
    ((List.range f.length).filter fun j => decide (i < j)).map fun j =>
      fork f[i]! f[j]! ::
        ((f.zipIdx).filter fun z => decide (z.2 ≠ i ∧ z.2 ≠ j)).map Prod.fst

def descendants : ℕ → Forest → List Forest
  | 0, f => [f]
  | r + 1, f => (mergeChoices f).flatMap (descendants r)

/-- Sparse weight of one specified merger sequence. `none` denotes an
unbounded root population, i.e. the survival parameter is zero. -/
def sequencePoly (k r : ℕ) (slot : Option ℕ) : Poly :=
  (List.range (r + 1)).map fun i =>
    let d : ℚ := (((List.range (r + 1)).filter fun j => decide (j ≠ i)).map
      fun j => (rate (k - j) : ℚ) - (rate (k - i) : ℚ)).prod
    match slot with
    | some v => (List.replicate (rate (k - i)) v, 1 / d)
    | none => ([], (if rate (k - i) = 0 then 1 else 0) / d)

def evolve (slot : Option ℕ) (f : Forest) : ForestDist :=
  (List.range f.length).flatMap fun r =>
    (descendants r f).map fun g => (g, sequencePoly f.length r slot)

def populationSlot (A : ℕ) : Option ℕ :=
  if A = 3 then some 0 else if A = 5 ∨ A = 7 then some 1 else none

def forestDistribution : Tree → ForestDist
  | leaf i => [([leaf i], [([], 1)])]
  | fork a b =>
      (forestDistribution a).flatMap fun u =>
        (forestDistribution b).flatMap fun v =>
          (evolve (populationSlot (mask (fork a b))) (u.1 ++ v.1)).map fun z =>
            (z.1, pmul (pmul u.2 v.2) z.2)

def geneDistribution (s : Tree) : GeneDist :=
  (forestDistribution s).filterMap fun z =>
    match z.1 with
    | [g] => some (g, z.2)
    | _ => none

def oneSample : Tree := fork (fork (leaf 0) (leaf 2)) (leaf 3)
def twoSample : Tree := fork (fork (fork (leaf 0) (leaf 1)) (leaf 2)) (leaf 3)

def scorePoly (s : Tree) (t : Candidate) : Poly :=
  (geneDistribution s).flatMap fun z => pscale (cost z.1 t : ℚ) z.2

def totalWeight (s : Tree) : Poly := (geneDistribution s).flatMap Prod.snd

def oneAB : Poly := [([1], 2/3)]
def oneWrong : Poly := [([], 1), ([1], -1/3)]
def twoAB : Poly := [([1], 2/3), ([0,1], 1/3), ([0,1,1,1], 1/6)]
def twoBC : Poly := [([], 1), ([1], -1/3), ([0,1], 1/6), ([0,1,1,1], -1/18)]
def twoAC : Poly := [([], 1), ([1], -1/3), ([0], 2/3), ([0,1], -1/6)]

def parameters (a x : ℝ) (v : ℕ) : ℝ := if v = 0 then a else x

noncomputable def score (s : Tree) (a x : ℝ) (t : Candidate) : ℝ :=
  peval (scorePoly s t) (parameters a x)

noncomputable def gap (a x : ℝ) : ℝ := x - 1 + a * x * (3 + 4*x^2) / 18

def StrictAnomaly (s : Tree) (a x : ℝ) : Prop :=
  ∃ t : Candidate, score s a x t < score s a x .ab

def UniqueMinimum (s : Tree) (a x : ℝ) (t : Candidate) : Prop :=
  ∀ u : Candidate, u ≠ t → score s a x t < score s a x u

/-- Copy-free generic tree facts used in the count reduction. -/
def occurrences (i : ℕ) : Tree → ℕ
  | leaf j => if j = i then 1 else 0
  | fork a b => occurrences i a + occurrences i b

def totalDepth (i : ℕ) : Tree → ℕ
  | leaf _ => 0
  | fork a b => totalDepth i a + totalDepth i b + occurrences i a + occurrences i b

def complementPieces (i : ℕ) : Tree → ℕ
  | leaf j => if j = i then 0 else 1
  | fork a b =>
      if occurrences i a + occurrences i b = 0 then 1
      else complementPieces i a + complementPieces i b

noncomputable def harmonic : ℕ → ℝ
  | 0 => 0
  | n + 1 => harmonic n + 1 / (n + 1 : ℝ)

/-- At least one A lineage, plus one B and one C, in a common root population.
`k` counts A lineages in excess of one. -/
noncomputable def boundaryGap (k : ℕ) : ℝ :=
  2 * harmonic (k + 3) - 4 + 2 / (3 * ((k : ℝ) + 2))

noncomputable def stateGap (n k : ℕ) : ℝ :=
  2 * harmonic (k + 1) - 4 +
    2 * ((k : ℝ) - 1) / (3 * (n : ℝ) * ((n : ℝ) - 1))

/-- A row of the spectral pure-death transition matrix. Terms retain their
lineage index j; the exponent is `rate j`. This recurrence is computable. -/
def countRow : ℕ → ℕ → List (ℕ × ℚ)
  | 0, _ => []
  | n + 1, k =>
      if k = n + 1 then [(n + 1, 1)] else
      let scaled := (countRow n k).map fun z =>
        (z.1, z.2 * (rate (n + 1) : ℚ) /
          ((rate (n + 1) : ℚ) - (rate z.1 : ℚ)))
      scaled ++ [(n + 1, -(scaled.map Prod.snd).sum)]

noncomputable def evalCount : List (ℕ × ℚ) → ℝ → ℝ
  | [], _ => 0
  | (j,c) :: rest, x => (c : ℝ) * x ^ rate j + evalCount rest x

noncomputable def countP (n k : ℕ) (x : ℝ) : ℝ := evalCount (countRow n k) x

/-- Count-reduced expected-cost contrast for arbitrary m samples of A.
Its link to the labeled Kingman genealogy is derived in the manuscript. -/
noncomputable def generalGap (m : ℕ) (a x : ℝ) : ℝ :=
  ∑ l ∈ Finset.range (m + 1), countP m l a *
    ∑ k ∈ Finset.range (l + 2), countP (l + 1) k x * stateGap (l + 1) k

end MultisampleAnomaly
-- END SHARED DEFINITIONS

namespace MultisampleAnomalyChallenge
open MultisampleAnomaly

theorem generated_polynomials :
    samePoly (scorePoly oneSample .ab) oneAB ∧
    samePoly (scorePoly oneSample .bc) oneWrong ∧
    samePoly (scorePoly oneSample .ac) oneWrong ∧
    samePoly (scorePoly twoSample .ab) twoAB ∧
    samePoly (scorePoly twoSample .bc) twoBC ∧
    samePoly (scorePoly twoSample .ac) twoAC ∧
    samePoly (totalWeight oneSample) [([],1)] ∧
    samePoly (totalWeight twoSample) [([],1)] := by
  sorry

theorem one_sample_consistent (a x : ℝ) (hx : x < 1) :
    UniqueMinimum oneSample a x .ab := by
  sorry

theorem two_sample_scores (a x : ℝ) :
    score twoSample a x .ab = 2*x/3 + a*(x/3+x^3/6) ∧
    score twoSample a x .bc = 1-x/3 + a*(x/6-x^3/18) ∧
    score twoSample a x .ac = 1-x/3 + a*(2/3-x/6) := by
  sorry

theorem exact_contrasts (a x : ℝ) :
    score twoSample a x .ab - score twoSample a x .bc = gap a x ∧
    score twoSample a x .ac - score twoSample a x .ab =
      (1-x)*(1+a*(x^2+x+4)/6) := by
  sorry

theorem two_sample_anomaly_iff (a x : ℝ) (ha : 0 ≤ a)
    (hx : 0 < x ∧ x < 1) :
    StrictAnomaly twoSample a x ↔ 0 < gap a x := by
  sorry

theorem phase_classification (a x : ℝ) (ha : 0 ≤ a)
    (hx : 0 < x ∧ x < 1) :
    (0 < gap a x → UniqueMinimum twoSample a x .bc) ∧
    (gap a x < 0 → UniqueMinimum twoSample a x .ab) ∧
    (gap a x = 0 →
      score twoSample a x .ab = score twoSample a x .bc ∧
      score twoSample a x .ab < score twoSample a x .ac) := by
  sorry

theorem threshold_inequality (a x : ℝ) (hx : 0 < x) :
    0 < gap a x ↔ 18*(1-x)/(x*(3+4*x^2)) < a := by
  sorry

theorem unique_two_copy_threshold (a : ℝ) (ha : 0 < a) :
    ∃! r : ℝ, 0 < r ∧ r < 1 ∧ gap a r = 0 := by
  sorry

theorem gap_increases_with_survival (a b x : ℝ) (hab : a < b) (hx : 0 < x) :
    gap a x < gap b x := by
  sorry

theorem rational_witness :
    UniqueMinimum oneSample (1/2) (9/10) .ab ∧
    UniqueMinimum twoSample (1/2) (9/10) .bc ∧
    score twoSample (1/2) (9/10) .ab = 3243/4000 ∧
    score twoSample (1/2) (9/10) .bc = 3019/4000 ∧
    score twoSample (1/2) (9/10) .ac = 23/24 ∧
    gap (1/2) (9/10) = 7/125 := by
  sorry

theorem complement_is_depth (i : ℕ) (t : Tree) (h : occurrences i t = 1) :
    complementPieces i t = totalDepth i t := by
  sorry

theorem root_cherry_recurrence (k : ℕ) :
    (((k:ℝ)+4)*((k:ℝ)+3)/2) * (2/(3*((k:ℝ)+3))) =
      1 + (((k:ℝ)+2)*((k:ℝ)+1)/2) * (2/(3*((k:ℝ)+2))) := by
  sorry

theorem singleton_survival_step (n k : ℝ) (hn : 1 < n) :
    (k*(k-1)/(n*(n-1))) * ((n-1)/(n+1)) = k*(k-1)/((n+1)*n) := by
  sorry

theorem state_gap_step_positive (n k : ℕ) (hn : 2 ≤ n) :
    0 < stateGap n (k+2) - stateGap n (k+1) := by
  sorry

theorem boundary_step (k : ℕ) :
    boundaryGap (k+1) - boundaryGap k =
      2*(3*(k:ℝ)^2+14*(k:ℝ)+14) /
        (3*((k:ℝ)+2)*((k:ℝ)+3)*((k:ℝ)+4)) := by
  sorry

theorem weighted_boundary_positive {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (k : ι → ℕ) (hw : ∀ i, 0 ≤ w i)
    (hpos : ∃ i, 0 < w i ∧ 0 < k i) :
    0 < ∑ i, w i * boundaryGap (k i) := by
  sorry

theorem general_gap_boundary (r : ℕ) :
    generalGap (r+2) 1 1 = boundaryGap (r+1) := by
  sorry

theorem arbitrary_samples_anomalous (r : ℕ) :
    ∃ a x : ℝ, 0 < a ∧ a < 1 ∧ 0 < x ∧ x < 1 ∧
      0 < generalGap (r+2) a x := by
  sorry

end MultisampleAnomalyChallenge
