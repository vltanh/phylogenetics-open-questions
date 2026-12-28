module
public import Mathlib

@[expose] public section
noncomputable section
-- BEGIN SHARED DEFINITIONS
namespace IMAC
open scoped BigOperators

/-- Red and blue leaves are distinguished by their occurrences in the tree. -/
inductive Gene where
  | red : Gene
  | blue : Gene
  | join : ℝ → Gene → Gene → Gene

def redCount : Gene → ℕ
  | .red => 1
  | .blue => 0
  | .join _ l r => redCount l + redCount r

def blueCount : Gene → ℕ
  | .red => 0
  | .blue => 1
  | .join _ l r => blueCount l + blueCount r

def mergeCount : Gene → ℕ
  | .red | .blue => 0
  | .join _ l r => mergeCount l + mergeCount r + 1

/-- Number of original cross-colour pairs first united by this merge. -/
def crossCount (l r : Gene) : ℕ :=
  redCount l * blueCount r + redCount r * blueCount l

/-- Explicit multiset, represented by a list, of cross-pair MRCA times. -/
def pairTimes : Gene → List ℝ
  | .red | .blue => []
  | .join t l r => pairTimes l ++ pairTimes r ++ List.replicate (crossCount l r) t

/-- Compressed evaluator: only the two descendant masses and one accumulated sum. -/
def massSum : Gene → ℝ
  | .red | .blue => 0
  | .join t l r => massSum l + massSum r + (crossCount l r : ℝ) * t

/-- Kingman total jump rate with `k+2` surviving lineages. -/
def rate (k : ℕ) : ℝ := ((k : ℝ) + 2) * ((k : ℝ) + 1) / 2

/-- First tagged-pair coalescence-time moment, by conditioning on the next jump. -/
def taggedFirst : ℕ → ℝ
  | 0 => 1
  | k+1 => 1 / rate (k+1) + (rate (k+1)-1) / rate (k+1) * taggedFirst k

/-- Second tagged-pair moment. Holding time and merger choice are independent. -/
def taggedSecond : ℕ → ℝ
  | 0 => 2
  | k+1 => 2 / rate (k+1)^2 +
      2 * (rate (k+1)-1) / rate (k+1)^2 * taggedFirst k +
      (rate (k+1)-1) / rate (k+1) * taggedSecond k

/-- Products of two tagged-pair times, when the pairs initially share one lineage. -/
def sharedRoot : ℝ := (1/3 : ℝ) * (2/9 + 2/3 + 2) + (2/3) * (2/9 + 1/3)

/-- Products of disjoint tagged pairs in the four-lineage coalescent. -/
def disjointRoot : ℝ := (2/6 : ℝ) * (2/36 + 1/6) +
  (4/6) * (2/36 + 2/6 + sharedRoot)

/-- Shared tagged pairs among `k+3` lineages; unrelated merges are retained. -/
def taggedShared : ℕ → ℝ
  | 0 => sharedRoot
  | k+1 => (4+(rate (k+2)-3)*taggedShared k)/rate (k+2)

/-- Disjoint tagged pairs among `k+4` lineages. -/
def taggedDisjoint : ℕ → ℝ
  | 0 => disjointRoot
  | k+1 => (2+4*taggedShared (k+1)+(rate (k+3)-6)*taggedDisjoint k)/rate (k+3)

/-- `x` is the probability that two conspecific lineages survive to divergence. -/
def sharedMoment (x : ℝ) : ℝ := (1-x)*2 + x*sharedRoot

def disjointMoment (x : ℝ) : ℝ :=
  (1-x)^2*2 + 2*x*(1-x)*sharedRoot + x^2*disjointRoot

/-- Exact unnormalised second-moment numerator, with `a+1` and `b+1` alleles. -/
def momentNumerator (a b : ℕ) (x : ℝ) : ℝ :=
  2 + ((a : ℝ)+(b : ℝ))*sharedMoment x +
    (a : ℝ)*(b : ℝ)*disjointMoment x

def locusSecond (a b : ℕ) (x : ℝ) : ℝ :=
  momentNumerator a b x / (((a : ℝ)+1)*((b : ℝ)+1))

/-- Pair-product table on actual allele-index pairs. -/
def pairKernel {A B : Type*} [DecidableEq A] [DecidableEq B]
    (x : ℝ) (i j : A × B) : ℝ :=
  disjointMoment x + (sharedMoment x-disjointMoment x)*
    ((if i.1=j.1 then 1 else 0)+(if i.2=j.2 then 1 else 0)) +
    (2-2*sharedMoment x+disjointMoment x)*
    (if i.1=j.1 then (if i.2=j.2 then 1 else 0) else 0)

/-- The expectation of a function of the number of failures in independent
Bernoulli trials with possibly unequal failure probabilities. -/
def bernExpect : List ℝ → (ℕ → ℝ) → ℝ
  | [], f => f 0
  | p :: ps, f => (1-p)*bernExpect ps f + p*bernExpect ps (fun k => f (k+1))

def bernTail (q : ℕ) (ps : List ℝ) : ℝ :=
  bernExpect ps (fun k => if q ≤ k then 1 else 0)

def IsMedian (q : ℕ) (y : Fin (2*q+1) → ℝ) (m : ℝ) : Prop :=
  q+1 ≤ (Finset.univ.filter (fun i => y i ≤ m)).card ∧
  q+1 ≤ (Finset.univ.filter (fun i => m ≤ y i)).card

noncomputable def average {Ω : Type*} (r : ℕ) (X : Fin r → Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ i, X i ω) / (r : ℝ)
end IMAC
-- END SHARED DEFINITIONS

namespace IMACChallenge
open IMAC MeasureTheory ProbabilityTheory
open scoped BigOperators

theorem pairTimes_length (g : Gene) :
    (pairTimes g).length = redCount g * blueCount g := by
  sorry

theorem compressed_sum (g : Gene) : massSum g = (pairTimes g).sum := by
  sorry

theorem linear_event_count (g : Gene) :
    mergeCount g + 1 = redCount g + blueCount g := by
  sorry

theorem tagged_first_exact (k : ℕ) : taggedFirst k = 1 := by
  sorry

theorem tagged_second_exact (k : ℕ) : taggedSecond k = 2 := by
  sorry

theorem tagged_shared_exact (k : ℕ) : taggedShared k = 4/3 := by
  sorry

theorem tagged_disjoint_exact (k : ℕ) : taggedDisjoint k = 11/9 := by
  sorry

theorem shared_moment_formula (x : ℝ) : sharedMoment x = 2-2*x/3 := by
  sorry

theorem disjoint_moment_formula (x : ℝ) :
    disjointMoment x = 2-4*x/3+5*x^2/9 := by
  sorry

theorem pair_kernel_sum (a b : ℕ) (x : ℝ) :
    (∑ i : Fin (a+1) × Fin (b+1),
      ∑ j : Fin (a+1) × Fin (b+1), pairKernel x i j) =
      (((a : ℝ)+1)*((b : ℝ)+1))*momentNumerator a b x := by
  sorry

theorem locus_expectation_bridge {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (a b : ℕ) (x : ℝ)
    (X : (Fin (a+1) × Fin (b+1)) → Ω → ℝ)
    (hX : ∀ i, MemLp (X i) 2 μ)
    (hpair : ∀ i j, (∫ ω, X i ω * X j ω ∂μ) = pairKernel x i j) :
    (∫ ω, ((∑ i, X i ω) / (((a : ℝ)+1)*((b : ℝ)+1)))^2 ∂μ) =
      locusSecond a b x := by
  sorry

theorem locus_second_le_two (a b : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    locusSecond a b x ≤ 2 := by
  sorry

theorem zero_divergence_variance (a b : ℕ) :
    locusSecond a b 1 - 1 =
      2/9 + (((a : ℝ)+(b : ℝ))/9+7/9) /
        (((a : ℝ)+1)*((b : ℝ)+1)) := by
  sorry

theorem minimum_second_moment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Y Z : Ω → ℝ)
    (hY : MemLp Y 2 μ) (hZ : MemLp Z 2 μ)
    (hdom : ∀ ω, 0 ≤ Z ω ∧ Z ω ≤ Y ω)
    (hm : (∫ ω, Y ω^2 ∂μ) ≤ 2) :
    (∫ ω, Z ω^2 ∂μ) ≤ 2 := by
  sorry

theorem block_variance {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (r : ℕ) (hr : 0 < r)
    (X : Fin r → Ω → ℝ) (hX : ∀ i, MemLp (X i) 2 μ)
    (hind : Pairwise (fun i j => IndepFun (X i) (X j) μ))
    (hm : ∀ i, (∫ ω, X i ω^2 ∂μ) ≤ 2) :
    variance (average r X) μ ≤ 2/(r : ℝ) := by
  sorry

theorem block_failure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (r : ℕ) (hr : 0 < r)
    (X : Fin r → Ω → ℝ) (hX : ∀ i, MemLp (X i) 2 μ)
    (hind : Pairwise (fun i j => IndepFun (X i) (X j) μ))
    (hm : ∀ i, (∫ ω, X i ω^2 ∂μ) ≤ 2)
    (b ε : ℝ) (hmean : ∀ i, (∫ ω, X i ω ∂μ) = b)
    (hε : 0 < ε) (hbudget : 16 ≤ (r : ℝ)*ε^2) :
    μ {ω | ε ≤ |average r X ω-b|} ≤ ENNReal.ofReal (1/8 : ℝ) := by
  sorry

theorem independent_bad_block_tail (q : ℕ) (ps : List ℝ)
    (hlen : ps.length = 2*q+1)
    (hp : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1/8) :
    bernTail (q+1) ps ≤ (1/2 : ℝ)^(q+1) := by
  sorry

theorem median_bad_count (q : ℕ) (y : Fin (2*q+1) → ℝ) (m b ε : ℝ)
    (hmedian : IsMedian q y m) (hbad : ε < |m-b|) :
    q+1 ≤ (Finset.univ.filter (fun i => ε < |y i-b|)).card := by
  sorry

theorem finite_coupling_bound {Ω : Type*} [Fintype Ω] (p f g : Ω → ℝ)
    (bad : Ω → Prop) [DecidablePred bad]
    (hp : ∀ ω, 0 ≤ p ω)
    (hf : ∀ ω, 0 ≤ f ω ∧ f ω ≤ 1)
    (hg : ∀ ω, 0 ≤ g ω ∧ g ω ≤ 1)
    (heq : ∀ ω, ¬bad ω → f ω=g ω) :
    |∑ ω, p ω*(f ω-g ω)| ≤ ∑ ω, if bad ω then p ω else 0 := by
  sorry

theorem jump_mixture_bound {Ω : Type*} [Fintype Ω] (p rate : Ω → ℝ)
    (R h : ℝ) (hp : ∀ ω, 0 ≤ p ω) (hnorm : ∑ ω, p ω=1)
    (hrate : ∀ ω, rate ω ≤ R) (hh : 0 ≤ h) :
    (∑ ω, p ω*(1-Real.exp (-rate ω*h))) ≤ R*h := by
  sorry

theorem inverse_root_range {d t b : ℝ} (ht : 0 ≤ t) (hb : 0 ≤ b)
    (hb1 : b ≤ 1) (heq : t+b=d) : max 0 (d-1) ≤ t ∧ t ≤ d := by
  sorry

theorem residual_transfer {t b bHat d ε ρ : ℝ}
    (hb : |bHat-b| ≤ ε) (hr : |t+bHat-d| ≤ ρ) :
    |t+b-d| ≤ ρ+ε := by
  sorry

theorem grid_root_cover (f fHat : ℝ → ℝ) {t g d ε K h : ℝ}
    (hroot : f t=d) (happrox : |fHat g-f g| ≤ ε)
    (hlip : |f g-f t| ≤ K*|g-t|) (hK : 0 ≤ K)
    (hgrid : |g-t| ≤ h) : |fHat g-d| ≤ ε+K*h := by
  sorry

theorem exclude_grid_point (f fHat : ℝ → ℝ) {g d ε : ℝ}
    (happrox : |fHat g-f g| ≤ ε) (hbad : ε < |fHat g-d|) : f g ≠ d := by
  sorry

theorem locus_variance_bridge {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (a b : ℕ) (x : ℝ)
    (X : (Fin (a+1) × Fin (b+1)) → Ω → ℝ)
    (hX : ∀ i, MemLp (X i) 2 μ)
    (hmean : ∀ i, (∫ ω, X i ω ∂μ) = 1)
    (hpair : ∀ i j, (∫ ω, X i ω * X j ω ∂μ) = pairKernel x i j) :
    variance (fun ω => (∑ i, X i ω) / (((a : ℝ)+1)*((b : ℝ)+1))) μ =
      locusSecond a b x - 1 := by
  sorry

end IMACChallenge
