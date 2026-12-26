import Mathlib

/- Source module: RandomRates.Defs -/
/-!
# Independent population-rate mixtures

All rates in this project are decay rates of one nonconstant substitution
eigenmode. For JC69, `rate = 4 * mutationRate / 3`.
The formulas integrate the continuous exponential coalescent waiting time.
Only the remaining, finite, rate environment is summed explicitly.
-/

noncomputable section

namespace RandomRatesChallenge

open scoped BigOperators

structure RateLaw (n : ℕ) where
  weight : Fin (n + 1) → ℝ
  rate : Fin (n + 1) → ℝ
  weight_pos : ∀ i, 0 < weight i
  weight_sum : ∑ i, weight i = 1
  rate_nonneg : ∀ i, 0 ≤ rate i

def mean {n : ℕ} (L : RateLaw n) (f : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i, L.weight i * f i

def pass (r t : ℝ) : ℝ := Real.exp (-r * t)

def survive (c r t : ℝ) : ℝ := Real.exp (-(c + 2 * r) * t)

def equilibrium (c r : ℝ) : ℝ := c / (c + 2 * r)

def singleNext (c r t F : ℝ) : ℝ :=
  equilibrium c r * (1 - survive c r t) + survive c r t * F

def edgePass {n : ℕ} (L : RateLaw n) (t : ℝ) : ℝ :=
  mean L (fun i => pass (L.rate i) t)

def edgeSecond {n : ℕ} (L : RateLaw n) (t : ℝ) : ℝ :=
  mean L (fun i => (pass (L.rate i) t) ^ 2)

def nextFactor {n : ℕ} (L : RateLaw n) (c t F : ℝ) : ℝ :=
  mean L (fun i => singleNext c (L.rate i) t F)

def rootFactor {n : ℕ} (L : RateLaw n) (c : ℝ) : ℝ :=
  mean L (fun i => equilibrium c (L.rate i))

structure Edge (n : ℕ) where
  law : RateLaw n
  coal : ℝ
  time : ℝ
  coal_pos : 0 < coal
  time_nonneg : 0 ≤ time

def edgeUpdate {n : ℕ} (e : Edge n) (F : ℝ) : ℝ :=
  nextFactor e.law e.coal e.time F

def edgeAttenuation {n : ℕ} (e : Edge n) : ℝ := edgePass e.law e.time

/-- The ancestry is listed from the youngest population towards the root. -/
def ancestralFactor {n : ℕ} : List (Edge n) → ℝ → ℝ
  | [], root => root
  | e :: es, root => edgeUpdate e (ancestralFactor es root)

/-- Explicit independent finite-environment expectation below the MRCA. -/
def pathExpectation {n : ℕ} : List (Edge n) → ℝ → ℝ
  | [], z => z
  | e :: es, z => mean e.law (fun i => pass (e.law.rate i) e.time * pathExpectation es z)

def pathAttenuation {n : ℕ} : List (Edge n) → ℝ
  | [] => 1
  | e :: es => edgeAttenuation e * pathAttenuation es

/-- The two descendant paths have disjoint populations; the third path starts at
their MRCA. This is the projected two-lineage MSC experiment. -/
def pairExpectation {n : ℕ} (left right ancestry : List (Edge n)) (root : ℝ) : ℝ :=
  pathExpectation left (pathExpectation right (ancestralFactor ancestry root))

def edgeLength (g child parent : ℝ) : ℝ :=
  -Real.log g + (Real.log child - Real.log parent) / 2

def jcDistance (q : ℝ) : ℝ := -(3 / 4 : ℝ) * Real.log q

/-- A path from an internal vertex downwards, storing attenuation and potential
of each new child. At a sampled leaf the final potential is 1. -/
def metricPathLength : ℝ → List (ℝ × ℝ) → ℝ
  | _, [] => 0
  | parent, (g, child) :: es => edgeLength g child parent + metricPathLength child es

def metricPathProduct : List (ℝ × ℝ) → ℝ
  | [] => 1
  | (g, _) :: es => g * metricPathProduct es

def metricPathFinal : ℝ → List (ℝ × ℝ) → ℝ
  | parent, [] => parent
  | _, (_, child) :: es => metricPathFinal child es

def PositiveAttenuations (es : List (ℝ × ℝ)) : Prop := ∀ x ∈ es, 0 < x.1

/-- Construct the metric coordinates along an actual MRCA-to-leaf path.
The final edge ends in one sampled lineage, so its child potential is 1. -/
def decoratePath {n : ℕ} : List (Edge n) → ℝ → List (ℝ × ℝ)
  | [], _ => []
  | [e], _ => [(edgeAttenuation e, 1)]
  | e :: f :: es, parent =>
      (edgeAttenuation e, edgeUpdate e parent) :: decoratePath (f :: es) (edgeUpdate e parent)

/-- Probability of an event under a finite law. This covers any finite alignment
alphabet, including unequal locus lengths. -/
def finiteProb {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (A : Ω → Prop) : ℝ := by
  classical
  exact ∑ x, if A x then p x else 0

end RandomRatesChallenge

/- Source module: RandomRates.FiniteMean -/
namespace RandomRatesChallenge

open scoped BigOperators

variable {n : ℕ} (L : RateLaw n)

@[simp] theorem mean_const (a : ℝ) : mean L (fun _ => a) = a := by
  sorry

theorem mean_add (f g : Fin (n + 1) → ℝ) :
    mean L (fun i => f i + g i) = mean L f + mean L g := by
  sorry

theorem mean_sub (f g : Fin (n + 1) → ℝ) :
    mean L (fun i => f i - g i) = mean L f - mean L g := by
  sorry

theorem mean_mul_const (f : Fin (n + 1) → ℝ) (a : ℝ) :
    mean L (fun i => f i * a) = mean L f * a := by
  sorry

theorem mean_const_mul (a : ℝ) (f : Fin (n + 1) → ℝ) :
    mean L (fun i => a * f i) = a * mean L f := by
  sorry

theorem mean_mono {f g : Fin (n + 1) → ℝ} (h : ∀ i, f i ≤ g i) :
    mean L f ≤ mean L g := by
  sorry

theorem mean_strict_mono {f g : Fin (n + 1) → ℝ}
    (h : ∀ i, f i ≤ g i) (j : Fin (n + 1)) (hj : f j < g j) :
    mean L f < mean L g := by
  sorry

theorem mean_nonneg {f : Fin (n + 1) → ℝ} (h : ∀ i, 0 ≤ f i) :
    0 ≤ mean L f := by
  sorry

theorem mean_pos {f : Fin (n + 1) → ℝ} (h : ∀ i, 0 < f i) :
    0 < mean L f := by
  sorry

theorem mean_le_const {f : Fin (n + 1) → ℝ} {a : ℝ} (h : ∀ i, f i ≤ a) :
    mean L f ≤ a := by
  sorry

theorem const_le_mean {f : Fin (n + 1) → ℝ} {a : ℝ} (h : ∀ i, a ≤ f i) :
    a ≤ mean L f := by
  sorry

/-- Exact finite variance identity, including arbitrary positive mixture weights. -/
theorem variance_identity (f : Fin (n + 1) → ℝ) :
    mean L (fun i => (f i - mean L f) ^ 2) =
      mean L (fun i => (f i) ^ 2) - (mean L f) ^ 2 := by
  sorry

theorem squared_mean_le_mean_square (f : Fin (n + 1) → ℝ) :
    (mean L f) ^ 2 ≤ mean L (fun i => (f i) ^ 2) := by
  sorry

end RandomRatesChallenge

/- Source module: RandomRates.Coalescent -/
namespace RandomRatesChallenge

theorem pass_pos (r t : ℝ) : 0 < pass r t := by
  sorry

theorem pass_le_one {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) : pass r t ≤ 1 := by
  sorry

theorem pass_square (r t : ℝ) : (pass r t) ^ 2 = Real.exp (-(2 * r) * t) := by
  sorry

theorem survive_split (c r t : ℝ) :
    survive c r t = Real.exp (-c * t) * (pass r t) ^ 2 := by
  sorry

theorem survive_pos (c r t : ℝ) : 0 < survive c r t := by
  sorry

theorem survive_le_one {c r t : ℝ} (hc : 0 < c) (hr : 0 ≤ r)
    (ht : 0 ≤ t) : survive c r t ≤ 1 := by
  sorry

theorem equilibrium_pos {c r : ℝ} (hc : 0 < c) (hr : 0 ≤ r) :
    0 < equilibrium c r := by
  sorry

theorem equilibrium_le_one {c r : ℝ} (hc : 0 < c) (hr : 0 ≤ r) :
    equilibrium c r ≤ 1 := by
  sorry

/-- Coalescence before the top of the edge contributes at least as much
correlation as coalescence at the top. The proof uses only exp(x) >= 1+x. -/
theorem early_lower {c r t : ℝ} (hc : 0 < c) (hr : 0 ≤ r)
    (ht : 0 ≤ t) :
    (pass r t) ^ 2 * (1 - Real.exp (-c * t)) ≤
      equilibrium c r * (1 - survive c r t) := by
  sorry

theorem early_strict {c r t : ℝ} (hc : 0 < c) (hr : 0 < r)
    (ht : 0 < t) :
    (pass r t) ^ 2 * (1 - Real.exp (-c * t)) <
      equilibrium c r * (1 - survive c r t) := by
  sorry

/-- A stronger floor retains the probability of coalescing inside the edge. -/
theorem single_floor {c r t F : ℝ} (hc : 0 < c) (hr : 0 ≤ r)
    (ht : 0 ≤ t) :
    (pass r t) ^ 2 * ((1 - Real.exp (-c * t)) + Real.exp (-c * t) * F) ≤
      singleNext c r t F := by
  sorry

theorem single_ge {c r t F : ℝ} (hc : 0 < c) (hr : 0 ≤ r)
    (ht : 0 ≤ t) (hF : F ≤ 1) :
    (pass r t) ^ 2 * F ≤ singleNext c r t F := by
  sorry

theorem single_gt_of_parent {c r t F : ℝ} (hc : 0 < c) (hr : 0 ≤ r)
    (ht : 0 < t) (hF : F < 1) :
    (pass r t) ^ 2 * F < singleNext c r t F := by
  sorry

theorem single_gt_of_rate {c r t F : ℝ} (hc : 0 < c) (hr : 0 < r)
    (ht : 0 < t) (hF : F ≤ 1) :
    (pass r t) ^ 2 * F < singleNext c r t F := by
  sorry

theorem single_pos {c r t F : ℝ} (hc : 0 < c) (hr : 0 ≤ r)
    (ht : 0 ≤ t) (hF : 0 < F) : 0 < singleNext c r t F := by
  sorry

theorem single_interval {c r t F lo hi : ℝ}
    (hc : 0 < c) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (he : lo ≤ equilibrium c r ∧ equilibrium c r ≤ hi)
    (hF : lo ≤ F ∧ F ≤ hi) :
    lo ≤ singleNext c r t F ∧ singleNext c r t F ≤ hi := by
  sorry

theorem single_le_one {c r t F : ℝ} (hc : 0 < c) (hr : 0 ≤ r)
    (ht : 0 ≤ t) (hF0 : 0 ≤ F) (hF1 : F ≤ 1) : singleNext c r t F ≤ 1 := by
  sorry

@[simp] theorem single_zero_time (c r F : ℝ) : singleNext c r 0 F = F := by
  sorry

theorem single_zero_rate (c t F : ℝ) (hc : c ≠ 0) :
    singleNext c 0 t F = (1 - Real.exp (-c * t)) + Real.exp (-c * t) * F := by
  sorry

end RandomRatesChallenge

/- Source module: RandomRates.Edges -/
namespace RandomRatesChallenge

open scoped BigOperators

variable {n : ℕ} (L : RateLaw n)

theorem edgePass_pos (t : ℝ) : 0 < edgePass L t := by
  sorry

theorem edgePass_le_one {t : ℝ} (ht : 0 ≤ t) : edgePass L t ≤ 1 := by
  sorry

theorem edgeSecond_ge (t : ℝ) : (edgePass L t) ^ 2 ≤ edgeSecond L t := by
  sorry

theorem nextFactor_pos {c t F : ℝ} (hc : 0 < c) (ht : 0 ≤ t)
    (hF : 0 < F) : 0 < nextFactor L c t F := by
  sorry

theorem nextFactor_le_one {c t F : ℝ} (hc : 0 < c) (ht : 0 ≤ t)
    (hF0 : 0 ≤ F) (hF1 : F ≤ 1) : nextFactor L c t F ≤ 1 := by
  sorry

theorem rootFactor_pos {c : ℝ} (hc : 0 < c) : 0 < rootFactor L c := by
  sorry

theorem rootFactor_le_one {c : ℝ} (hc : 0 < c) : rootFactor L c ≤ 1 := by
  sorry

theorem rootFactor_lt_one_of_rate {c : ℝ} (hc : 0 < c)
    (j : Fin (n + 1)) (hj : 0 < L.rate j) : rootFactor L c < 1 := by
  sorry

theorem nextFactor_lt_one_of_parent {c t F : ℝ} (hc : 0 < c) (ht : 0 ≤ t)
    (hF0 : 0 ≤ F) (hF1 : F < 1) : nextFactor L c t F < 1 := by
  sorry

theorem nextFactor_lt_one_of_rate {c t F : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hF0 : 0 ≤ F) (hF1 : F ≤ 1) (j : Fin (n + 1)) (hj : 0 < L.rate j) :
    nextFactor L c t F < 1 := by
  sorry

theorem rootFactor_one_iff {c : ℝ} (hc : 0 < c) :
    rootFactor L c = 1 ↔ ∀ i, L.rate i = 0 := by
  sorry

theorem nextFactor_one_iff {c t F : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hF0 : 0 ≤ F) (hF1 : F ≤ 1) :
    nextFactor L c t F = 1 ↔ F = 1 ∧ ∀ i, L.rate i = 0 := by
  sorry

/-- The exact gain separates variation of edge attenuation from coalescence gain. -/
theorem mixture_gain_identity (c t F : ℝ) :
    nextFactor L c t F - (edgePass L t) ^ 2 * F =
      mean L (fun i => (pass (L.rate i) t - edgePass L t) ^ 2) * F +
      mean L (fun i => singleNext c (L.rate i) t F - (pass (L.rate i) t) ^ 2 * F) := by
  sorry

theorem mixture_floor {c t F : ℝ} (hc : 0 < c) (ht : 0 ≤ t) (hF : 0 ≤ F) :
    (edgePass L t) ^ 2 * ((1 - Real.exp (-c * t)) + Real.exp (-c * t) * F) ≤
      nextFactor L c t F := by
  sorry

theorem nextFactor_ge {c t F : ℝ} (hc : 0 < c) (ht : 0 ≤ t)
    (hF0 : 0 ≤ F) (hF1 : F ≤ 1) :
    (edgePass L t) ^ 2 * F ≤ nextFactor L c t F := by
  sorry

theorem nextFactor_gt_of_parent {c t F : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hF0 : 0 ≤ F) (hF1 : F < 1) :
    (edgePass L t) ^ 2 * F < nextFactor L c t F := by
  sorry

theorem nextFactor_gt_of_rate {c t F : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hF0 : 0 ≤ F) (hF1 : F ≤ 1) (j : Fin (n + 1)) (hj : 0 < L.rate j) :
    (edgePass L t) ^ 2 * F < nextFactor L c t F := by
  sorry

theorem nextFactor_equality_iff {c t F : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hF0 : 0 ≤ F) (hF1 : F ≤ 1) :
    nextFactor L c t F = (edgePass L t) ^ 2 * F ↔
      F = 1 ∧ ∀ i, L.rate i = 0 := by
  sorry

theorem twice_edgeLength {g child parent : ℝ} (hg : 0 < g) (hp : 0 < parent) :
    2 * edgeLength g child parent = Real.log child - Real.log (g ^ 2 * parent) := by
  sorry

theorem edgeLength_nonneg {g child parent : ℝ} (hg : 0 < g) (hp : 0 < parent)
    (h : g ^ 2 * parent ≤ child) : 0 ≤ edgeLength g child parent := by
  sorry

theorem edgeLength_pos {g child parent : ℝ} (hg : 0 < g) (hp : 0 < parent)
    (h : g ^ 2 * parent < child) : 0 < edgeLength g child parent := by
  sorry

theorem edgeLength_zero_iff {g child parent : ℝ} (hg : 0 < g) (hc : 0 < child)
    (hp : 0 < parent) : edgeLength g child parent = 0 ↔ child = g ^ 2 * parent := by
  sorry

theorem population_edge_zero_iff {c t F : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hF0 : 0 < F) (hF1 : F ≤ 1) :
    edgeLength (edgePass L t) (nextFactor L c t F) F = 0 ↔
      F = 1 ∧ ∀ i, L.rate i = 0 := by
  sorry

theorem population_edge_nonneg {c t F : ℝ} (hc : 0 < c) (ht : 0 ≤ t)
    (hF0 : 0 < F) (hF1 : F ≤ 1) :
    0 ≤ edgeLength (edgePass L t) (nextFactor L c t F) F := by
  sorry

theorem pendant_edge_nonneg {t F : ℝ} (ht : 0 ≤ t) (hF0 : 0 < F) (hF1 : F ≤ 1) :
    0 ≤ edgeLength (edgePass L t) 1 F := by
  sorry

theorem ancestralFactor_bounds (es : List (Edge n)) {root : ℝ}
    (hroot0 : 0 < root) (hroot1 : root ≤ 1) :
    0 < ancestralFactor es root ∧ ancestralFactor es root ≤ 1 := by
  sorry

theorem ancestralFactor_lt_one (es : List (Edge n)) {root : ℝ}
    (hroot0 : 0 < root) (hroot1 : root < 1) : ancestralFactor es root < 1 := by
  sorry

theorem ancestralFactor_one_iff (es : List (Edge n)) {root : ℝ}
    (hroot0 : 0 < root) (hroot1 : root ≤ 1)
    (ht : ∀ e ∈ es, 0 < e.time) :
    ancestralFactor es root = 1 ↔ root = 1 ∧ ∀ e ∈ es, ∀ i, e.law.rate i = 0 := by
  sorry

/-- Mutation in the ancestral root population alone makes every positive-time
internal species edge strictly positive in the recovered metric. -/
theorem positive_edge_from_informative_root (rootLaw : RateLaw n) {rootCoal : ℝ}
    (hrootCoal : 0 < rootCoal) (j : Fin (n + 1)) (hj : 0 < rootLaw.rate j)
    (ancestry : List (Edge n)) {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    0 < edgeLength (edgePass L t)
      (nextFactor L c t (ancestralFactor ancestry (rootFactor rootLaw rootCoal)))
      (ancestralFactor ancestry (rootFactor rootLaw rootCoal)) := by
  sorry

end RandomRatesChallenge

/- Source module: RandomRates.Paths -/
namespace RandomRatesChallenge

open scoped BigOperators

variable {n : ℕ}

/-- Evaluate the actual nested sum over independent population environments. -/
theorem pathExpectation_factor (es : List (Edge n)) (z : ℝ) :
    pathExpectation es z = pathAttenuation es * z := by
  sorry

theorem pair_factorization (left right ancestry : List (Edge n)) (root : ℝ) :
    pairExpectation left right ancestry root =
      pathAttenuation left * pathAttenuation right * ancestralFactor ancestry root := by
  sorry

theorem pathAttenuation_pos (es : List (Edge n)) : 0 < pathAttenuation es := by
  sorry

theorem pathAttenuation_le_one (es : List (Edge n)) : pathAttenuation es ≤ 1 := by
  sorry

theorem metricPathProduct_pos {es : List (ℝ × ℝ)} (h : PositiveAttenuations es) :
    0 < metricPathProduct es := by
  sorry

/-- The potential correction telescopes along paths, without any clock. -/
theorem metricPath_telescope (parent : ℝ) (es : List (ℝ × ℝ))
    (h : PositiveAttenuations es) :
    metricPathLength parent es = -Real.log (metricPathProduct es) +
      (Real.log (metricPathFinal parent es) - Real.log parent) / 2 := by
  sorry

theorem pair_path_metric (F : ℝ) (left right : List (ℝ × ℝ))
    (hF : 0 < F) (hl : PositiveAttenuations left) (hr : PositiveAttenuations right)
    (hlend : metricPathFinal F left = 1) (hrend : metricPathFinal F right = 1) :
    -Real.log (metricPathProduct left * metricPathProduct right * F) =
      metricPathLength F left + metricPathLength F right := by
  sorry

theorem decorate_product (es : List (Edge n)) (F : ℝ) :
    metricPathProduct (decoratePath es F) = pathAttenuation es := by
  sorry

theorem decorate_final (es : List (Edge n)) (F : ℝ) (hne : es ≠ []) :
    metricPathFinal F (decoratePath es F) = 1 := by
  sorry

theorem decorate_positive (es : List (Edge n)) (F : ℝ) :
    PositiveAttenuations (decoratePath es F) := by
  sorry

theorem decorate_length_nonneg (es : List (Edge n)) {F : ℝ}
    (hF0 : 0 < F) (hF1 : F ≤ 1) :
    0 ≤ metricPathLength F (decoratePath es F) := by
  sorry

/-- Constructive additivity for every projected pair experiment. No tree metric
or desired factorization is assumed as a hypothesis. -/
theorem constructed_pair_metric (left right ancestry : List (Edge n))
    {root : ℝ} (hroot0 : 0 < root) (hroot1 : root ≤ 1)
    (hl : left ≠ []) (hr : right ≠ []) :
    -Real.log (pairExpectation left right ancestry root) =
      metricPathLength (ancestralFactor ancestry root)
        (decoratePath left (ancestralFactor ancestry root)) +
      metricPathLength (ancestralFactor ancestry root)
        (decoratePath right (ancestralFactor ancestry root)) := by
  sorry

/-- A finite family of substitution eigenmodes preserves the same split by
summing its independently derived additive lengths. -/
theorem sum_modes_four_point {ι : Type*} [Fintype ι]
    (ab ac ad bc bd cd : ι → ℝ)
    (h1 : ∀ i, ab i + cd i ≤ ac i + bd i)
    (h2 : ∀ i, ac i + bd i = ad i + bc i) :
    (∑ i, ab i) + (∑ i, cd i) ≤ (∑ i, ac i) + (∑ i, bd i) ∧
    (∑ i, ac i) + (∑ i, bd i) = (∑ i, ad i) + (∑ i, bc i) := by
  sorry

end RandomRatesChallenge

/- Source module: RandomRates.Bounds -/
namespace RandomRatesChallenge

variable {n : ℕ}

theorem equilibrium_bounds {c r clo chi rlo rhi : ℝ}
    (hclo : 0 < clo) (hc : clo ≤ c) (hc' : c ≤ chi)
    (hrlo : 0 ≤ rlo) (hr : rlo ≤ r) (hr' : r ≤ rhi) :
    clo / (clo + 2 * rhi) ≤ equilibrium c r ∧
      equilibrium c r ≤ chi / (chi + 2 * rlo) := by
  sorry

theorem nextFactor_interval (L : RateLaw n) {c t F lo hi : ℝ}
    (hc : 0 < c) (ht : 0 ≤ t)
    (he : ∀ i, lo ≤ equilibrium c (L.rate i) ∧ equilibrium c (L.rate i) ≤ hi)
    (hF : lo ≤ F ∧ F ≤ hi) :
    lo ≤ nextFactor L c t F ∧ nextFactor L c t F ≤ hi := by
  sorry

theorem rootFactor_interval (L : RateLaw n) {c lo hi : ℝ}
    (he : ∀ i, lo ≤ equilibrium c (L.rate i) ∧ equilibrium c (L.rate i) ≤ hi) :
    lo ≤ rootFactor L c ∧ rootFactor L c ≤ hi := by
  sorry

theorem ancestralFactor_interval (es : List (Edge n)) {root lo hi : ℝ}
    (hroot : lo ≤ root ∧ root ≤ hi)
    (he : ∀ e ∈ es, ∀ i, lo ≤ equilibrium e.coal (e.law.rate i) ∧
      equilibrium e.coal (e.law.rate i) ≤ hi) :
    lo ≤ ancestralFactor es root ∧ ancestralFactor es root ≤ hi := by
  sorry

theorem edgePass_lower (L : RateLaw n) {t rhi : ℝ} (ht : 0 ≤ t)
    (hr : ∀ i, L.rate i ≤ rhi) :
    Real.exp (-rhi * t) ≤ edgePass L t := by
  sorry

def pathTime {n : ℕ} : List (Edge n) → ℝ
  | [] => 0
  | e :: es => e.time + pathTime es

theorem pathAttenuation_lower (es : List (Edge n)) {rhi : ℝ}
    (hr : ∀ e ∈ es, ∀ i, e.law.rate i ≤ rhi) :
    Real.exp (-rhi * pathTime es) ≤ pathAttenuation es := by
  sorry

theorem pairExpectation_lower (left right ancestry : List (Edge n))
    {root rhi lo : ℝ} (hlo : 0 ≤ lo)
    (hF : lo ≤ ancestralFactor ancestry root)
    (hl : ∀ e ∈ left, ∀ i, e.law.rate i ≤ rhi)
    (hr : ∀ e ∈ right, ∀ i, e.law.rate i ≤ rhi) :
    Real.exp (-rhi * (pathTime left + pathTime right)) * lo ≤
      pairExpectation left right ancestry root := by
  sorry

/-- Quantitative gain valid for any known upper bound K on the ancestral factor. -/
theorem nextFactor_scaled_lower (L : RateLaw n) {c t F K : ℝ}
    (hc : 0 < c) (ht : 0 ≤ t) (hF : 0 ≤ F) (hK : 0 < K) (hFK : F ≤ K) :
    (edgePass L t) ^ 2 * F *
      (Real.exp (-c * t) + (1 - Real.exp (-c * t)) / K) ≤ nextFactor L c t F := by
  sorry

theorem edgeLength_quantitative (L : RateLaw n) {c t F K : ℝ}
    (hc : 0 < c) (ht : 0 ≤ t) (hF : 0 < F) (hK : 0 < K) (hFK : F ≤ K) :
    (1 / 2 : ℝ) * Real.log (Real.exp (-c * t) + (1 - Real.exp (-c * t)) / K) ≤
      edgeLength (edgePass L t) (nextFactor L c t F) F := by
  sorry

/-- The literal uniform effective-edge bound used in the data theorem. -/
theorem uniform_internal_lower (L : RateLaw n) {c t F clo chi rlo f : ℝ}
    (hclo : 0 < clo) (hc : clo ≤ c) (hchi : 0 < chi) (hrlo : 0 < rlo)
    (hf : 0 < f) (ht : f ≤ t) (hF : 0 < F)
    (hFU : F ≤ chi / (chi + 2 * rlo)) :
    (1 / 2 : ℝ) * Real.log (1 + (2 * rlo / chi) * (1 - Real.exp (-clo * f))) ≤
      edgeLength (edgePass L t) (nextFactor L c t F) F := by
  sorry

theorem uniform_pair_lower (left right ancestry : List (Edge n))
    {root rhi lo D : ℝ} (hrhi : 0 ≤ rhi) (hlo : 0 ≤ lo)
    (hF : lo ≤ ancestralFactor ancestry root)
    (hl : ∀ e ∈ left, ∀ i, e.law.rate i ≤ rhi)
    (hr : ∀ e ∈ right, ∀ i, e.law.rate i ≤ rhi)
    (hD : pathTime left + pathTime right ≤ D) :
    Real.exp (-rhi * D) * lo ≤ pairExpectation left right ancestry root := by
  sorry

end RandomRatesChallenge

/- Source module: RandomRates.Sampling -/
namespace RandomRatesChallenge

open scoped BigOperators

/-- The radius uses the minimum true correlation, not the unknown individual q. -/
theorem log_stability {rho eps q observed : ℝ} (hrho : 0 < rho)
    (heps : 0 ≤ eps) (hq : rho ≤ q)
    (herr : |observed - q| ≤ rho * (1 - Real.exp (-eps))) :
    0 < observed ∧ |Real.log observed - Real.log q| ≤ eps := by
  sorry

theorem four_point_stability {a b c d A B C D gap eps : ℝ}
    (hgap : a + b + gap ≤ c + d) (heps : 4 * eps < gap)
    (hA : |A - a| ≤ eps) (hB : |B - b| ≤ eps)
    (hC : |C - c| ≤ eps) (hD : |D - d| ≤ eps) :
    A + B < C + D := by
  sorry

theorem finiteProb_mono {Ω : Type*} [Fintype Ω] (p : Ω → ℝ)
    (hp : ∀ x, 0 ≤ p x) {A B : Ω → Prop} (h : ∀ x, A x → B x) :
    finiteProb p A ≤ finiteProb p B := by
  sorry

theorem finite_union_bound {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (A : ι → Ω → Prop) :
    finiteProb p (fun x => ∃ i, A i x) ≤ ∑ i, finiteProb p (A i) := by
  sorry

/-- Generic probability transfer from coordinate bounds. Concentration.lean
derives the weighted Hoeffding instance from independent bounded locus variables. -/
theorem failure_from_coordinate_tails {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (bad : Ω → Prop) (A : ι → Ω → Prop)
    {B : ℝ} (hcover : ∀ x, bad x → ∃ i, A i x)
    (htails : ∀ i, finiteProb p (A i) ≤ B) :
    finiteProb p bad ≤ (Fintype.card ι : ℝ) * B := by
  sorry

end RandomRatesChallenge

/- Source module: RandomRates.Concentration -/
/-!
Weighted Hoeffding bounds for independent loci. Dependence among the sites
within one locus is allowed: X i is the entire locus's mismatch fraction.
These declarations use Mathlib's proved bounded-variable Hoeffding lemma,
independent-sum closure, and Chernoff bound, rather than assuming a tail bound.
-/

namespace RandomRatesChallenge

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

noncomputable section

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem weighted_centered_subgaussian (X : ι → Ω → ℝ) (a : ι → ℝ)
    (hi : iIndepFun X μ) (hm : ∀ i, AEMeasurable (X i) μ)
    (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) :
    HasSubgaussianMGF
      (fun ω => ∑ i, a i * (X i ω - ∫ x, X i x ∂μ))
      (∑ i, NNReal.mk (a i ^ 2) (sq_nonneg (a i)) * (1 / 4)) μ := by
  sorry

theorem weighted_hoeffding (X : ι → Ω → ℝ) (a : ι → ℝ)
    (hi : iIndepFun X μ) (hm : ∀ i, AEMeasurable (X i) μ)
    (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (ha : 0 < ∑ i, a i ^ 2) {eps : ℝ} (heps : 0 ≤ eps) :
    μ.real {ω | eps ≤ |∑ i, a i * (X i ω - ∫ x, X i x ∂μ)|} ≤
      2 * Real.exp (-2 * eps ^ 2 / (∑ i, a i ^ 2)) := by
  sorry

theorem normalized_weight_squares (w : ι → ℝ) :
    (∑ i, (w i / (∑ j, w j)) ^ 2) =
      (∑ i, w i ^ 2) / (∑ i, w i) ^ 2 := by
  sorry

theorem weighted_hoeffding_effective_loci (X : ι → Ω → ℝ) (w : ι → ℝ)
    (hi : iIndepFun X μ) (hm : ∀ i, AEMeasurable (X i) μ)
    (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hw : (∑ i, w i) ≠ 0) (hw2 : 0 < ∑ i, w i ^ 2)
    {eps : ℝ} (heps : 0 ≤ eps) :
    μ.real {ω | eps ≤
      |∑ i, (w i / (∑ j, w j)) * (X i ω - ∫ x, X i x ∂μ)|} ≤
      2 * Real.exp (-2 * eps ^ 2 * ((∑ i, w i) ^ 2 / (∑ i, w i ^ 2))) := by
  sorry

/-- No independence between different taxon pairs is required. -/
theorem weighted_hoeffding_union {κ : Type*} [Fintype κ]
    (X : κ → ι → Ω → ℝ) (a : ι → ℝ)
    (hi : ∀ j, iIndepFun (X j) μ) (hm : ∀ j i, AEMeasurable (X j i) μ)
    (hb : ∀ j i, ∀ᵐ ω ∂μ, X j i ω ∈ Set.Icc (0 : ℝ) 1)
    (ha : 0 < ∑ i, a i ^ 2) {eps : ℝ} (heps : 0 ≤ eps) :
    μ.real {ω | ∃ j, eps ≤ |∑ i, a i * (X j i ω - ∫ x, X j i x ∂μ)|} ≤
      (Fintype.card κ : ℝ) *
        (2 * Real.exp (-2 * eps ^ 2 / (∑ i, a i ^ 2))) := by
  sorry

/-- The JC69 correction q = 1 - 4p/3 gives the constant 9/8. -/
theorem metal_correlation_hoeffding (X : ι → Ω → ℝ) (w : ι → ℝ)
    (hi : iIndepFun X μ) (hm : ∀ i, AEMeasurable (X i) μ)
    (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hw : (∑ i, w i) ≠ 0) (hw2 : 0 < ∑ i, w i ^ 2)
    {eta : ℝ} (heta : 0 ≤ eta) :
    μ.real {ω | eta ≤
      |(1 - (4 / 3 : ℝ) * ∑ i, (w i / (∑ j, w j)) * X i ω) -
       (1 - (4 / 3 : ℝ) * ∑ i, (w i / (∑ j, w j)) * (∫ x, X i x ∂μ))|} ≤
      2 * Real.exp (-(9 / 8 : ℝ) * eta ^ 2 *
        ((∑ i, w i) ^ 2 / (∑ i, w i ^ 2))) := by
  sorry

end
end RandomRatesChallenge

/- Source module: RandomRates.NeighborJoining -/
/-!
Literal neighbor-joining formulas under pendant shifts. These identities
justify applying the classical all-edge safety radius after lengthening
the pendant edges of both the true and observed dissimilarities equally.
The neighbor-joining safety-radius theorem itself remains cited background.
-/

noncomputable section

namespace RandomRatesChallenge

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def shiftedDistance (d : ι → ι → ℝ) (s : ι → ℝ) (i j : ι) : ℝ :=
  d i j + s i + s j - if i = j then 2 * s i else 0

def njRow (d : ι → ι → ℝ) (i : ι) : ℝ := ∑ j, d i j

def njQ (d : ι → ι → ℝ) (i j : ι) : ℝ :=
  ((Fintype.card ι : ℝ) - 2) * d i j - njRow d i - njRow d j

def njReduced (d : ι → ι → ℝ) (i j k : ι) : ℝ :=
  (d i k + d j k - d i j) / 2

theorem shiftedDistance_of_ne (d : ι → ι → ℝ) (s : ι → ℝ)
    {i j : ι} (hij : i ≠ j) :
    shiftedDistance d s i j = d i j + s i + s j := by
  sorry

theorem shiftedDistance_diag (d : ι → ι → ℝ) (s : ι → ℝ) (i : ι) :
    shiftedDistance d s i i = d i i := by
  sorry

theorem nj_row_shift (d : ι → ι → ℝ) (s : ι → ℝ) (i : ι) :
    njRow (shiftedDistance d s) i =
      njRow d i + ((Fintype.card ι : ℝ) - 2) * s i + ∑ j, s j := by
  sorry

theorem nj_q_shift (d : ι → ι → ℝ) (s : ι → ℝ)
    {i j : ι} (hij : i ≠ j) :
    njQ (shiftedDistance d s) i j = njQ d i j - 2 * ∑ k, s k := by
  sorry

theorem nj_reduction_shift (d : ι → ι → ℝ) (s : ι → ℝ)
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    njReduced (shiftedDistance d s) i j k = njReduced d i j k + s k := by
  sorry

theorem pendant_shift_preserves_error (d observed : ι → ι → ℝ)
    (s : ι → ℝ) (i j : ι) :
    |shiftedDistance observed s i j - shiftedDistance d s i j| =
      |observed i j - d i j| := by
  sorry

end RandomRatesChallenge

end
