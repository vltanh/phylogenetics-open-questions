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
  simp [mean, ← Finset.sum_mul, L.weight_sum]

theorem mean_add (f g : Fin (n + 1) → ℝ) :
    mean L (fun i => f i + g i) = mean L f + mean L g := by
  simp [mean, mul_add, Finset.sum_add_distrib]

theorem mean_sub (f g : Fin (n + 1) → ℝ) :
    mean L (fun i => f i - g i) = mean L f - mean L g := by
  simp [mean, mul_sub, Finset.sum_sub_distrib]

theorem mean_mul_const (f : Fin (n + 1) → ℝ) (a : ℝ) :
    mean L (fun i => f i * a) = mean L f * a := by
  unfold mean
  rw [Finset.sum_mul]
  simp only [mul_assoc]

theorem mean_const_mul (a : ℝ) (f : Fin (n + 1) → ℝ) :
    mean L (fun i => a * f i) = a * mean L f := by
  unfold mean
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem mean_mono {f g : Fin (n + 1) → ℝ} (h : ∀ i, f i ≤ g i) :
    mean L f ≤ mean L g := by
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (h i) (L.weight_pos i).le

theorem mean_strict_mono {f g : Fin (n + 1) → ℝ}
    (h : ∀ i, f i ≤ g i) (j : Fin (n + 1)) (hj : f j < g j) :
    mean L f < mean L g := by
  apply Finset.sum_lt_sum
  · intro i _
    exact mul_le_mul_of_nonneg_left (h i) (L.weight_pos i).le
  · exact ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left hj (L.weight_pos j)⟩

theorem mean_nonneg {f : Fin (n + 1) → ℝ} (h : ∀ i, 0 ≤ f i) :
    0 ≤ mean L f := by
  simpa using mean_mono L (f := fun _ => 0) h

theorem mean_pos {f : Fin (n + 1) → ℝ} (h : ∀ i, 0 < f i) :
    0 < mean L f := by
  have h' := mean_strict_mono L (f := fun _ => 0) (g := f)
    (fun i => (h i).le) 0 (h 0)
  simpa using h'

theorem mean_le_const {f : Fin (n + 1) → ℝ} {a : ℝ} (h : ∀ i, f i ≤ a) :
    mean L f ≤ a := by
  simpa using mean_mono L h

theorem const_le_mean {f : Fin (n + 1) → ℝ} {a : ℝ} (h : ∀ i, a ≤ f i) :
    a ≤ mean L f := by
  simpa using mean_mono L h

/-- Exact finite variance identity, including arbitrary positive mixture weights. -/
theorem variance_identity (f : Fin (n + 1) → ℝ) :
    mean L (fun i => (f i - mean L f) ^ 2) =
      mean L (fun i => (f i) ^ 2) - (mean L f) ^ 2 := by
  have h : (fun i => (f i - mean L f) ^ 2) =
      (fun i => (f i) ^ 2 - (2 * mean L f) * f i + (mean L f) ^ 2) := by
    funext i
    ring
  rw [h, mean_add, mean_sub, mean_const_mul, mean_const]
  ring

theorem squared_mean_le_mean_square (f : Fin (n + 1) → ℝ) :
    (mean L f) ^ 2 ≤ mean L (fun i => (f i) ^ 2) := by
  have h := mean_nonneg L (fun i => sq_nonneg (f i - mean L f))
  rw [variance_identity] at h
  linarith

end RandomRatesChallenge

/- Source module: RandomRates.Coalescent -/
namespace RandomRatesChallenge

theorem pass_pos (r t : ℝ) : 0 < pass r t := Real.exp_pos _

theorem pass_le_one {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) : pass r t ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  nlinarith

theorem pass_square (r t : ℝ) : (pass r t) ^ 2 = Real.exp (-(2 * r) * t) := by
  simp only [pass, pow_two]
  rw [← Real.exp_add]
  congr 1
  ring

theorem survive_split (c r t : ℝ) :
    survive c r t = Real.exp (-c * t) * (pass r t) ^ 2 := by
  rw [pass_square, ← Real.exp_add]
  unfold survive
  congr 1
  ring

theorem survive_pos (c r t : ℝ) : 0 < survive c r t := Real.exp_pos _

theorem survive_le_one {c r t : ℝ} (hc : 0 < c) (hr : 0 ≤ r)
    (ht : 0 ≤ t) : survive c r t ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  nlinarith

theorem equilibrium_pos {c r : ℝ} (hc : 0 < c) (hr : 0 ≤ r) :
    0 < equilibrium c r := by
  unfold equilibrium
  exact div_pos hc (by linarith)

theorem equilibrium_le_one {c r : ℝ} (hc : 0 < c) (hr : 0 ≤ r) :
    equilibrium c r ≤ 1 := by
  unfold equilibrium
  exact (div_le_one (by linarith : 0 < c + 2 * r)).mpr (by linarith)

/-- Coalescence before the top of the edge contributes at least as much
correlation as coalescence at the top. The proof uses only exp(x) >= 1+x. -/
theorem early_lower {c r t : ℝ} (hc : 0 < c) (hr : 0 ≤ r)
    (ht : 0 ≤ t) :
    (pass r t) ^ 2 * (1 - Real.exp (-c * t)) ≤
      equilibrium c r * (1 - survive c r t) := by
  let x := Real.exp (-c * t)
  let y := Real.exp (-(2 * r) * t)
  have hy : 0 < y := Real.exp_pos _
  have hcancel : Real.exp (2 * r * t) * y = 1 := by
    dsimp [y]
    rw [← Real.exp_add]
    convert Real.exp_zero using 1 <;> ring
  have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2 * r * t)) hy.le
  rw [hcancel] at h1
  have h2 : 1 - x ≤ c * t := by
    dsimp [x]
    linarith [Real.add_one_le_exp (-c * t)]
  have h3 := mul_le_mul_of_nonneg_left h1 hc.le
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * r * y)
  have hd : 0 < c + 2 * r := by linarith
  rw [pass_square, survive_split, pass_square]
  change y * (1 - x) ≤ c / (c + 2 * r) * (1 - x * y)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hd).mpr
  nlinarith

theorem early_strict {c r t : ℝ} (hc : 0 < c) (hr : 0 < r)
    (ht : 0 < t) :
    (pass r t) ^ 2 * (1 - Real.exp (-c * t)) <
      equilibrium c r * (1 - survive c r t) := by
  let x := Real.exp (-c * t)
  let y := Real.exp (-(2 * r) * t)
  have hy : 0 < y := Real.exp_pos _
  have hcancel : Real.exp (2 * r * t) * y = 1 := by
    dsimp [y]
    rw [← Real.exp_add]
    convert Real.exp_zero using 1 <;> ring
  have harg : 2 * r * t ≠ 0 := by positivity
  have h1 := mul_lt_mul_of_pos_right (Real.add_one_lt_exp harg) hy
  rw [hcancel] at h1
  have h2 : 1 - x ≤ c * t := by
    dsimp [x]
    linarith [Real.add_one_le_exp (-c * t)]
  have h3 := mul_lt_mul_of_pos_left h1 hc
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * r * y)
  have hd : 0 < c + 2 * r := by linarith
  rw [pass_square, survive_split, pass_square]
  change y * (1 - x) < c / (c + 2 * r) * (1 - x * y)
  rw [div_mul_eq_mul_div]
  apply (lt_div_iff₀ hd).mpr
  nlinarith

/-- A stronger floor retains the probability of coalescing inside the edge. -/
theorem single_floor {c r t F : ℝ} (hc : 0 < c) (hr : 0 ≤ r)
    (ht : 0 ≤ t) :
    (pass r t) ^ 2 * ((1 - Real.exp (-c * t)) + Real.exp (-c * t) * F) ≤
      singleNext c r t F := by
  have h := early_lower hc hr ht
  unfold singleNext
  rw [survive_split c r t] at *
  nlinarith

theorem single_ge {c r t F : ℝ} (hc : 0 < c) (hr : 0 ≤ r)
    (ht : 0 ≤ t) (hF : F ≤ 1) :
    (pass r t) ^ 2 * F ≤ singleNext c r t F := by
  have h := single_floor (F := F) hc hr ht
  have hx : Real.exp (-c * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hprod : 0 ≤ (1 - Real.exp (-c * t)) * (1 - F) :=
    mul_nonneg (by linarith) (by linarith)
  have hmul := mul_nonneg (sq_nonneg (pass r t)) hprod
  nlinarith

theorem single_gt_of_parent {c r t F : ℝ} (hc : 0 < c) (hr : 0 ≤ r)
    (ht : 0 < t) (hF : F < 1) :
    (pass r t) ^ 2 * F < singleNext c r t F := by
  have h := single_floor (F := F) hc hr ht.le
  have hx : Real.exp (-c * t) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith)
  have hprod : 0 < (1 - Real.exp (-c * t)) * (1 - F) :=
    mul_pos (by linarith) (by linarith)
  have hmul := mul_pos (sq_pos_of_pos (pass_pos r t)) hprod
  nlinarith

theorem single_gt_of_rate {c r t F : ℝ} (hc : 0 < c) (hr : 0 < r)
    (ht : 0 < t) (hF : F ≤ 1) :
    (pass r t) ^ 2 * F < singleNext c r t F := by
  have h := early_strict hc hr ht
  have hx : Real.exp (-c * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hprod := mul_nonneg (sq_nonneg (pass r t))
    (mul_nonneg (by linarith : 0 ≤ 1 - Real.exp (-c * t)) (by linarith : 0 ≤ 1 - F))
  unfold singleNext
  rw [survive_split c r t] at *
  nlinarith

theorem single_pos {c r t F : ℝ} (hc : 0 < c) (hr : 0 ≤ r)
    (ht : 0 ≤ t) (hF : 0 < F) : 0 < singleNext c r t F := by
  have he := equilibrium_pos hc hr
  have hs := survive_pos c r t
  have hs1 := survive_le_one hc hr ht
  have ha : 0 ≤ equilibrium c r * (1 - survive c r t) :=
    mul_nonneg he.le (by linarith)
  have hb := mul_pos hs hF
  unfold singleNext
  linarith

theorem single_interval {c r t F lo hi : ℝ}
    (hc : 0 < c) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (he : lo ≤ equilibrium c r ∧ equilibrium c r ≤ hi)
    (hF : lo ≤ F ∧ F ≤ hi) :
    lo ≤ singleNext c r t F ∧ singleNext c r t F ≤ hi := by
  have hs0 := (survive_pos c r t).le
  have hs1 := survive_le_one hc hr ht
  have h1 := mul_le_mul_of_nonneg_right he.1 (by linarith : 0 ≤ 1 - survive c r t)
  have h2 := mul_le_mul_of_nonneg_left hF.1 hs0
  have h3 := mul_le_mul_of_nonneg_right he.2 (by linarith : 0 ≤ 1 - survive c r t)
  have h4 := mul_le_mul_of_nonneg_left hF.2 hs0
  unfold singleNext
  constructor <;> nlinarith

theorem single_le_one {c r t F : ℝ} (hc : 0 < c) (hr : 0 ≤ r)
    (ht : 0 ≤ t) (hF0 : 0 ≤ F) (hF1 : F ≤ 1) : singleNext c r t F ≤ 1 :=
  (single_interval hc hr ht ⟨(equilibrium_pos hc hr).le, equilibrium_le_one hc hr⟩
    ⟨hF0, hF1⟩).2

@[simp] theorem single_zero_time (c r F : ℝ) : singleNext c r 0 F = F := by
  simp [singleNext, survive]

theorem single_zero_rate (c t F : ℝ) (hc : c ≠ 0) :
    singleNext c 0 t F = (1 - Real.exp (-c * t)) + Real.exp (-c * t) * F := by
  simp [singleNext, equilibrium, survive, hc]

end RandomRatesChallenge

/- Source module: RandomRates.Edges -/
namespace RandomRatesChallenge

open scoped BigOperators

variable {n : ℕ} (L : RateLaw n)

theorem edgePass_pos (t : ℝ) : 0 < edgePass L t :=
  mean_pos L (fun i => pass_pos (L.rate i) t)

theorem edgePass_le_one {t : ℝ} (ht : 0 ≤ t) : edgePass L t ≤ 1 :=
  mean_le_const L (fun i => pass_le_one (L.rate_nonneg i) ht)

theorem edgeSecond_ge (t : ℝ) : (edgePass L t) ^ 2 ≤ edgeSecond L t :=
  squared_mean_le_mean_square L _

theorem nextFactor_pos {c t F : ℝ} (hc : 0 < c) (ht : 0 ≤ t)
    (hF : 0 < F) : 0 < nextFactor L c t F :=
  mean_pos L (fun i => single_pos hc (L.rate_nonneg i) ht hF)

theorem nextFactor_le_one {c t F : ℝ} (hc : 0 < c) (ht : 0 ≤ t)
    (hF0 : 0 ≤ F) (hF1 : F ≤ 1) : nextFactor L c t F ≤ 1 :=
  mean_le_const L (fun i => single_le_one hc (L.rate_nonneg i) ht hF0 hF1)

theorem rootFactor_pos {c : ℝ} (hc : 0 < c) : 0 < rootFactor L c :=
  mean_pos L (fun i => equilibrium_pos hc (L.rate_nonneg i))

theorem rootFactor_le_one {c : ℝ} (hc : 0 < c) : rootFactor L c ≤ 1 :=
  mean_le_const L (fun i => equilibrium_le_one hc (L.rate_nonneg i))

theorem rootFactor_lt_one_of_rate {c : ℝ} (hc : 0 < c)
    (j : Fin (n + 1)) (hj : 0 < L.rate j) : rootFactor L c < 1 := by
  have hstrict : equilibrium c (L.rate j) < 1 := by
    unfold equilibrium
    exact (div_lt_one (by linarith : 0 < c + 2 * L.rate j)).mpr (by linarith)
  have hm := mean_strict_mono L (fun i => equilibrium_le_one hc (L.rate_nonneg i)) j hstrict
  simpa [rootFactor] using hm

theorem nextFactor_lt_one_of_parent {c t F : ℝ} (hc : 0 < c) (ht : 0 ≤ t)
    (hF0 : 0 ≤ F) (hF1 : F < 1) : nextFactor L c t F < 1 := by
  have each : ∀ i, singleNext c (L.rate i) t F < 1 := by
    intro i
    have hs0 := survive_pos c (L.rate i) t
    have hs1 := survive_le_one hc (L.rate_nonneg i) ht
    have he1 := equilibrium_le_one hc (L.rate_nonneg i)
    have heprod := mul_le_mul_of_nonneg_right he1
      (by linarith : 0 ≤ 1 - survive c (L.rate i) t)
    have hgap := mul_pos hs0 (by linarith : 0 < 1 - F)
    unfold singleNext
    nlinarith
  have hm := mean_strict_mono L (fun i => (each i).le) 0 (each 0)
  simpa [nextFactor] using hm

theorem nextFactor_lt_one_of_rate {c t F : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hF0 : 0 ≤ F) (hF1 : F ≤ 1) (j : Fin (n + 1)) (hj : 0 < L.rate j) :
    nextFactor L c t F < 1 := by
  have he : equilibrium c (L.rate j) < 1 := by
    unfold equilibrium
    exact (div_lt_one (by linarith : 0 < c + 2 * L.rate j)).mpr (by linarith)
  have hs : survive c (L.rate j) t < 1 := by
    apply Real.exp_lt_one_iff.mpr
    nlinarith
  have hg := mul_pos (by linarith : 0 < 1 - equilibrium c (L.rate j))
    (by linarith : 0 < 1 - survive c (L.rate j) t)
  have hf := mul_nonneg (survive_pos c (L.rate j) t).le (by linarith : 0 ≤ 1 - F)
  have hstrict : singleNext c (L.rate j) t F < 1 := by
    unfold singleNext
    nlinarith
  have hm := mean_strict_mono L
    (fun i => single_le_one hc (L.rate_nonneg i) ht.le hF0 hF1) j hstrict
  simpa [nextFactor] using hm

theorem rootFactor_one_iff {c : ℝ} (hc : 0 < c) :
    rootFactor L c = 1 ↔ ∀ i, L.rate i = 0 := by
  constructor
  · intro h i
    by_contra hn
    have hr : 0 < L.rate i := lt_of_le_of_ne (L.rate_nonneg i) (Ne.symm hn)
    have hh := rootFactor_lt_one_of_rate L hc i hr
    linarith
  · intro hr
    simp [rootFactor, mean, equilibrium, hr, hc.ne', L.weight_sum]

theorem nextFactor_one_iff {c t F : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hF0 : 0 ≤ F) (hF1 : F ≤ 1) :
    nextFactor L c t F = 1 ↔ F = 1 ∧ ∀ i, L.rate i = 0 := by
  constructor
  · intro h
    have hF : F = 1 := by
      by_contra hn
      have hh := nextFactor_lt_one_of_parent L hc ht.le hF0 (lt_of_le_of_ne hF1 hn)
      linarith
    refine ⟨hF, fun i => ?_⟩
    by_contra hn
    have hr : 0 < L.rate i := lt_of_le_of_ne (L.rate_nonneg i) (Ne.symm hn)
    have hh := nextFactor_lt_one_of_rate L hc ht hF0 hF1 i hr
    linarith
  · rintro ⟨rfl, hr⟩
    unfold nextFactor
    have he : (fun i => singleNext c (L.rate i) t 1) = (fun _ => (1 : ℝ)) := by
      funext i
      rw [hr, single_zero_rate c t 1 hc.ne']
      ring
    rw [he, mean_const]

/-- The exact gain separates variation of edge attenuation from coalescence gain. -/
theorem mixture_gain_identity (c t F : ℝ) :
    nextFactor L c t F - (edgePass L t) ^ 2 * F =
      mean L (fun i => (pass (L.rate i) t - edgePass L t) ^ 2) * F +
      mean L (fun i => singleNext c (L.rate i) t F - (pass (L.rate i) t) ^ 2 * F) := by
  unfold edgePass nextFactor
  rw [variance_identity L (fun i => pass (L.rate i) t), mean_sub, mean_mul_const]
  ring

theorem mixture_floor {c t F : ℝ} (hc : 0 < c) (ht : 0 ≤ t) (hF : 0 ≤ F) :
    (edgePass L t) ^ 2 * ((1 - Real.exp (-c * t)) + Real.exp (-c * t) * F) ≤
      nextFactor L c t F := by
  let K := (1 - Real.exp (-c * t)) + Real.exp (-c * t) * F
  have hs : Real.exp (-c * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hK : 0 ≤ K := by
    dsimp [K]
    exact add_nonneg (by linarith) (mul_nonneg (Real.exp_pos _).le hF)
  have hm := mean_mono L (fun i => single_floor (F := F) hc (L.rate_nonneg i) ht)
  rw [mean_mul_const] at hm
  have hv := mul_le_mul_of_nonneg_right (edgeSecond_ge L t) hK
  exact hv.trans hm

theorem nextFactor_ge {c t F : ℝ} (hc : 0 < c) (ht : 0 ≤ t)
    (hF0 : 0 ≤ F) (hF1 : F ≤ 1) :
    (edgePass L t) ^ 2 * F ≤ nextFactor L c t F := by
  have hm := mean_mono L (fun i => single_ge hc (L.rate_nonneg i) ht hF1)
  rw [mean_mul_const] at hm
  exact (mul_le_mul_of_nonneg_right (edgeSecond_ge L t) hF0).trans hm

theorem nextFactor_gt_of_parent {c t F : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hF0 : 0 ≤ F) (hF1 : F < 1) :
    (edgePass L t) ^ 2 * F < nextFactor L c t F := by
  have hm := mean_strict_mono L
    (fun i => single_ge hc (L.rate_nonneg i) ht.le hF1.le) 0
    (single_gt_of_parent hc (L.rate_nonneg 0) ht hF1)
  rw [mean_mul_const] at hm
  exact (mul_le_mul_of_nonneg_right (edgeSecond_ge L t) hF0).trans_lt hm

theorem nextFactor_gt_of_rate {c t F : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hF0 : 0 ≤ F) (hF1 : F ≤ 1) (j : Fin (n + 1)) (hj : 0 < L.rate j) :
    (edgePass L t) ^ 2 * F < nextFactor L c t F := by
  have hm := mean_strict_mono L
    (fun i => single_ge hc (L.rate_nonneg i) ht.le hF1) j
    (single_gt_of_rate hc hj ht hF1)
  rw [mean_mul_const] at hm
  exact (mul_le_mul_of_nonneg_right (edgeSecond_ge L t) hF0).trans_lt hm

theorem nextFactor_equality_iff {c t F : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hF0 : 0 ≤ F) (hF1 : F ≤ 1) :
    nextFactor L c t F = (edgePass L t) ^ 2 * F ↔
      F = 1 ∧ ∀ i, L.rate i = 0 := by
  constructor
  · intro h
    have hF : F = 1 := by
      by_contra hn
      have hlt : F < 1 := lt_of_le_of_ne hF1 hn
      have hh := nextFactor_gt_of_parent L hc ht hF0 hlt
      linarith
    refine ⟨hF, fun i => ?_⟩
    by_contra hn
    have hr : 0 < L.rate i := lt_of_le_of_ne (L.rate_nonneg i) (Ne.symm hn)
    have hh := nextFactor_gt_of_rate L hc ht hF0 hF1 i hr
    linarith
  · rintro ⟨rfl, hr⟩
    have hg : edgePass L t = 1 := by
      simp [edgePass, hr, pass, mean, L.weight_sum]
    have hn : nextFactor L c t 1 = 1 := by
      unfold nextFactor
      have he : (fun i => singleNext c (L.rate i) t 1) = (fun _ => (1 : ℝ)) := by
        funext i
        rw [hr, single_zero_rate c t 1 hc.ne']
        ring
      rw [he, mean_const]
    rw [hg, hn]
    norm_num

theorem twice_edgeLength {g child parent : ℝ} (hg : 0 < g) (hp : 0 < parent) :
    2 * edgeLength g child parent = Real.log child - Real.log (g ^ 2 * parent) := by
  rw [Real.log_mul (pow_ne_zero _ hg.ne') hp.ne', Real.log_pow]
  unfold edgeLength
  ring

theorem edgeLength_nonneg {g child parent : ℝ} (hg : 0 < g) (hp : 0 < parent)
    (h : g ^ 2 * parent ≤ child) : 0 ≤ edgeLength g child parent := by
  have hpos : 0 < g ^ 2 * parent := mul_pos (sq_pos_of_pos hg) hp
  have hl := Real.log_le_log hpos h
  have he := twice_edgeLength (child := child) hg hp
  linarith

theorem edgeLength_pos {g child parent : ℝ} (hg : 0 < g) (hp : 0 < parent)
    (h : g ^ 2 * parent < child) : 0 < edgeLength g child parent := by
  have hpos : 0 < g ^ 2 * parent := mul_pos (sq_pos_of_pos hg) hp
  have hl := Real.log_lt_log hpos h
  have he := twice_edgeLength (child := child) hg hp
  linarith

theorem edgeLength_zero_iff {g child parent : ℝ} (hg : 0 < g) (hc : 0 < child)
    (hp : 0 < parent) : edgeLength g child parent = 0 ↔ child = g ^ 2 * parent := by
  have he := twice_edgeLength (child := child) hg hp
  have hprod : 0 < g ^ 2 * parent := mul_pos (sq_pos_of_pos hg) hp
  constructor
  · intro h
    apply Real.log_injOn_pos (Set.mem_Ioi.mpr hc) (Set.mem_Ioi.mpr hprod)
    linarith
  · intro h
    rw [h] at he ⊢
    linarith

theorem population_edge_zero_iff {c t F : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hF0 : 0 < F) (hF1 : F ≤ 1) :
    edgeLength (edgePass L t) (nextFactor L c t F) F = 0 ↔
      F = 1 ∧ ∀ i, L.rate i = 0 := by
  rw [edgeLength_zero_iff (edgePass_pos L t) (nextFactor_pos L hc ht.le hF0) hF0]
  exact nextFactor_equality_iff L hc ht hF0.le hF1

theorem population_edge_nonneg {c t F : ℝ} (hc : 0 < c) (ht : 0 ≤ t)
    (hF0 : 0 < F) (hF1 : F ≤ 1) :
    0 ≤ edgeLength (edgePass L t) (nextFactor L c t F) F :=
  edgeLength_nonneg (edgePass_pos L t) hF0 (nextFactor_ge L hc ht hF0.le hF1)

theorem pendant_edge_nonneg {t F : ℝ} (ht : 0 ≤ t) (hF0 : 0 < F) (hF1 : F ≤ 1) :
    0 ≤ edgeLength (edgePass L t) 1 F := by
  have hg0 := edgePass_pos L t
  have hg1 := edgePass_le_one L ht
  have hg2 : (edgePass L t) ^ 2 ≤ 1 := by nlinarith
  have hmul := mul_le_mul hg2 hF1 hF0.le (by norm_num : (0 : ℝ) ≤ 1)
  exact edgeLength_nonneg hg0 hF0 (by simpa using hmul)

theorem ancestralFactor_bounds (es : List (Edge n)) {root : ℝ}
    (hroot0 : 0 < root) (hroot1 : root ≤ 1) :
    0 < ancestralFactor es root ∧ ancestralFactor es root ≤ 1 := by
  induction es with
  | nil => exact ⟨hroot0, hroot1⟩
  | cons e es ih =>
    exact ⟨nextFactor_pos e.law e.coal_pos e.time_nonneg ih.1,
      nextFactor_le_one e.law e.coal_pos e.time_nonneg ih.1.le ih.2⟩

theorem ancestralFactor_lt_one (es : List (Edge n)) {root : ℝ}
    (hroot0 : 0 < root) (hroot1 : root < 1) : ancestralFactor es root < 1 := by
  induction es with
  | nil => exact hroot1
  | cons e es ih =>
    exact nextFactor_lt_one_of_parent e.law e.coal_pos e.time_nonneg
      (ancestralFactor_bounds es hroot0 hroot1.le).1.le ih

theorem ancestralFactor_one_iff (es : List (Edge n)) {root : ℝ}
    (hroot0 : 0 < root) (hroot1 : root ≤ 1)
    (ht : ∀ e ∈ es, 0 < e.time) :
    ancestralFactor es root = 1 ↔ root = 1 ∧ ∀ e ∈ es, ∀ i, e.law.rate i = 0 := by
  induction es with
  | nil => simp [ancestralFactor]
  | cons e es ih =>
    have hF := ancestralFactor_bounds es hroot0 hroot1
    have htail : ∀ f ∈ es, 0 < f.time := fun f hf => ht f (by simp [hf])
    change nextFactor e.law e.coal e.time (ancestralFactor es root) = 1 ↔ _
    rw [nextFactor_one_iff e.law e.coal_pos (ht e (by simp)) hF.1.le hF.2, ih htail]
    constructor
    · rintro ⟨⟨hr, hs⟩, he⟩
      refine ⟨hr, fun f hf => ?_⟩
      rcases List.mem_cons.mp hf with rfl | hf
      · exact he
      · exact hs f hf
    · rintro ⟨hr, hs⟩
      exact ⟨⟨hr, fun f hf => hs f (by simp [hf])⟩, hs e (by simp)⟩

/-- Mutation in the ancestral root population alone makes every positive-time
internal species edge strictly positive in the recovered metric. -/
theorem positive_edge_from_informative_root (rootLaw : RateLaw n) {rootCoal : ℝ}
    (hrootCoal : 0 < rootCoal) (j : Fin (n + 1)) (hj : 0 < rootLaw.rate j)
    (ancestry : List (Edge n)) {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    0 < edgeLength (edgePass L t)
      (nextFactor L c t (ancestralFactor ancestry (rootFactor rootLaw rootCoal)))
      (ancestralFactor ancestry (rootFactor rootLaw rootCoal)) := by
  have hr0 := rootFactor_pos rootLaw hrootCoal
  have hr1 := rootFactor_lt_one_of_rate rootLaw hrootCoal j hj
  have hF0 := (ancestralFactor_bounds ancestry hr0 hr1.le).1
  have hF1 := ancestralFactor_lt_one ancestry hr0 hr1
  exact edgeLength_pos (edgePass_pos L t) hF0
    (nextFactor_gt_of_parent L hc ht hF0.le hF1)

end RandomRatesChallenge

/- Source module: RandomRates.Paths -/
namespace RandomRatesChallenge

open scoped BigOperators

variable {n : ℕ}

/-- Evaluate the actual nested sum over independent population environments. -/
theorem pathExpectation_factor (es : List (Edge n)) (z : ℝ) :
    pathExpectation es z = pathAttenuation es * z := by
  induction es with
  | nil => simp [pathExpectation, pathAttenuation]
  | cons e es ih =>
    simp only [pathExpectation, ih, mean_mul_const, pathAttenuation,
      edgeAttenuation, edgePass]
    ring

theorem pair_factorization (left right ancestry : List (Edge n)) (root : ℝ) :
    pairExpectation left right ancestry root =
      pathAttenuation left * pathAttenuation right * ancestralFactor ancestry root := by
  unfold pairExpectation
  rw [pathExpectation_factor, pathExpectation_factor]
  ring

theorem pathAttenuation_pos (es : List (Edge n)) : 0 < pathAttenuation es := by
  induction es with
  | nil => norm_num [pathAttenuation]
  | cons e es ih =>
    exact mul_pos (edgePass_pos e.law e.time) ih

theorem pathAttenuation_le_one (es : List (Edge n)) : pathAttenuation es ≤ 1 := by
  induction es with
  | nil => norm_num [pathAttenuation]
  | cons e es ih =>
    exact (mul_le_mul (edgePass_le_one e.law e.time_nonneg) ih
      (pathAttenuation_pos es).le (by norm_num : (0 : ℝ) ≤ 1)).trans_eq (by ring)

theorem metricPathProduct_pos {es : List (ℝ × ℝ)} (h : PositiveAttenuations es) :
    0 < metricPathProduct es := by
  induction es with
  | nil => norm_num [metricPathProduct]
  | cons e es ih =>
    apply mul_pos (h e (by simp))
    apply ih
    intro x hx
    exact h x (by simp [hx])

/-- The potential correction telescopes along paths, without any clock. -/
theorem metricPath_telescope (parent : ℝ) (es : List (ℝ × ℝ))
    (h : PositiveAttenuations es) :
    metricPathLength parent es = -Real.log (metricPathProduct es) +
      (Real.log (metricPathFinal parent es) - Real.log parent) / 2 := by
  induction es generalizing parent with
  | nil => simp [metricPathLength, metricPathProduct, metricPathFinal]
  | cons e es ih =>
    rcases e with ⟨g, child⟩
    have hg : 0 < g := h (g, child) (by simp)
    have hs : PositiveAttenuations es := by
      intro x hx
      exact h x (by simp [hx])
    rw [metricPathLength, metricPathProduct, metricPathFinal, ih child hs,
      Real.log_mul hg.ne' (metricPathProduct_pos hs).ne']
    unfold edgeLength
    ring

theorem pair_path_metric (F : ℝ) (left right : List (ℝ × ℝ))
    (hF : 0 < F) (hl : PositiveAttenuations left) (hr : PositiveAttenuations right)
    (hlend : metricPathFinal F left = 1) (hrend : metricPathFinal F right = 1) :
    -Real.log (metricPathProduct left * metricPathProduct right * F) =
      metricPathLength F left + metricPathLength F right := by
  rw [metricPath_telescope F left hl, metricPath_telescope F right hr, hlend, hrend]
  rw [Real.log_mul (mul_pos (metricPathProduct_pos hl) (metricPathProduct_pos hr)).ne' hF.ne',
    Real.log_mul (metricPathProduct_pos hl).ne' (metricPathProduct_pos hr).ne']
  simp only [Real.log_one]
  ring

theorem decorate_product (es : List (Edge n)) (F : ℝ) :
    metricPathProduct (decoratePath es F) = pathAttenuation es := by
  induction es generalizing F with
  | nil => rfl
  | cons e es ih =>
    cases es with
    | nil => simp [decoratePath, metricPathProduct, pathAttenuation]
    | cons f fs =>
      simp only [decoratePath, metricPathProduct, pathAttenuation]
      rw [ih, pathAttenuation]

theorem decorate_final (es : List (Edge n)) (F : ℝ) (hne : es ≠ []) :
    metricPathFinal F (decoratePath es F) = 1 := by
  induction es generalizing F with
  | nil => exact (hne rfl).elim
  | cons e es ih =>
    cases es with
    | nil => rfl
    | cons f fs =>
      simp only [decoratePath, metricPathFinal]
      exact ih (edgeUpdate e F) (by simp)

theorem decorate_positive (es : List (Edge n)) (F : ℝ) :
    PositiveAttenuations (decoratePath es F) := by
  induction es generalizing F with
  | nil => simp [decoratePath, PositiveAttenuations]
  | cons e es ih =>
    cases es with
    | nil =>
      intro x hx
      have he : x = (edgeAttenuation e, 1) := by simpa [decoratePath] using hx
      rw [he]
      exact edgePass_pos e.law e.time
    | cons f fs =>
      intro x hx
      simp only [decoratePath, List.mem_cons] at hx
      rcases hx with he | hs
      · rw [he]
        exact edgePass_pos e.law e.time
      · exact ih (edgeUpdate e F) x hs

theorem decorate_length_nonneg (es : List (Edge n)) {F : ℝ}
    (hF0 : 0 < F) (hF1 : F ≤ 1) :
    0 ≤ metricPathLength F (decoratePath es F) := by
  induction es generalizing F with
  | nil => norm_num [decoratePath, metricPathLength]
  | cons e es ih =>
    cases es with
    | nil =>
      simpa [decoratePath, metricPathLength, edgeAttenuation] using
        pendant_edge_nonneg e.law e.time_nonneg hF0 hF1
    | cons f fs =>
      have hchild0 := nextFactor_pos e.law e.coal_pos e.time_nonneg hF0
      have hchild1 := nextFactor_le_one e.law e.coal_pos e.time_nonneg hF0.le hF1
      exact add_nonneg
        (population_edge_nonneg e.law e.coal_pos e.time_nonneg hF0 hF1)
        (ih hchild0 hchild1)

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
  have hF := ancestralFactor_bounds ancestry hroot0 hroot1
  have h := pair_path_metric (ancestralFactor ancestry root)
    (decoratePath left (ancestralFactor ancestry root))
    (decoratePath right (ancestralFactor ancestry root)) hF.1
    (decorate_positive _ _) (decorate_positive _ _)
    (decorate_final _ _ hl) (decorate_final _ _ hr)
  rw [decorate_product, decorate_product] at h
  rw [pair_factorization]
  exact h

/-- A finite family of substitution eigenmodes preserves the same split by
summing its independently derived additive lengths. -/
theorem sum_modes_four_point {ι : Type*} [Fintype ι]
    (ab ac ad bc bd cd : ι → ℝ)
    (h1 : ∀ i, ab i + cd i ≤ ac i + bd i)
    (h2 : ∀ i, ac i + bd i = ad i + bc i) :
    (∑ i, ab i) + (∑ i, cd i) ≤ (∑ i, ac i) + (∑ i, bd i) ∧
    (∑ i, ac i) + (∑ i, bd i) = (∑ i, ad i) + (∑ i, bc i) := by
  constructor
  · simpa only [← Finset.sum_add_distrib] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => h1 i)
  · simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => h2 i)

end RandomRatesChallenge

/- Source module: RandomRates.Bounds -/
namespace RandomRatesChallenge

variable {n : ℕ}

theorem equilibrium_bounds {c r clo chi rlo rhi : ℝ}
    (hclo : 0 < clo) (hc : clo ≤ c) (hc' : c ≤ chi)
    (hrlo : 0 ≤ rlo) (hr : rlo ≤ r) (hr' : r ≤ rhi) :
    clo / (clo + 2 * rhi) ≤ equilibrium c r ∧
      equilibrium c r ≤ chi / (chi + 2 * rlo) := by
  have hc0 : 0 < c := hclo.trans_le hc
  have hchi0 : 0 < chi := hc0.trans_le hc'
  have hr0 : 0 ≤ r := hrlo.trans hr
  have hrhi0 : 0 ≤ rhi := hr0.trans hr'
  have hden : 0 < c + 2 * r := by linarith
  have hdenlo : 0 < clo + 2 * rhi := by linarith
  have hdenhi : 0 < chi + 2 * rlo := by linarith
  constructor
  · unfold equilibrium
    apply (div_le_div_iff₀ hdenlo hden).mpr
    have hmul := mul_le_mul hc hr' hr0 hc0.le
    nlinarith
  · unfold equilibrium
    apply (div_le_div_iff₀ hden hdenhi).mpr
    have hmul := mul_le_mul hc' hr hrlo hchi0.le
    nlinarith

theorem nextFactor_interval (L : RateLaw n) {c t F lo hi : ℝ}
    (hc : 0 < c) (ht : 0 ≤ t)
    (he : ∀ i, lo ≤ equilibrium c (L.rate i) ∧ equilibrium c (L.rate i) ≤ hi)
    (hF : lo ≤ F ∧ F ≤ hi) :
    lo ≤ nextFactor L c t F ∧ nextFactor L c t F ≤ hi := by
  constructor
  · exact const_le_mean L (fun i => (single_interval hc (L.rate_nonneg i) ht (he i) hF).1)
  · exact mean_le_const L (fun i => (single_interval hc (L.rate_nonneg i) ht (he i) hF).2)

theorem rootFactor_interval (L : RateLaw n) {c lo hi : ℝ}
    (he : ∀ i, lo ≤ equilibrium c (L.rate i) ∧ equilibrium c (L.rate i) ≤ hi) :
    lo ≤ rootFactor L c ∧ rootFactor L c ≤ hi := by
  exact ⟨const_le_mean L (fun i => (he i).1), mean_le_const L (fun i => (he i).2)⟩

theorem ancestralFactor_interval (es : List (Edge n)) {root lo hi : ℝ}
    (hroot : lo ≤ root ∧ root ≤ hi)
    (he : ∀ e ∈ es, ∀ i, lo ≤ equilibrium e.coal (e.law.rate i) ∧
      equilibrium e.coal (e.law.rate i) ≤ hi) :
    lo ≤ ancestralFactor es root ∧ ancestralFactor es root ≤ hi := by
  induction es with
  | nil => exact hroot
  | cons e es ih =>
    exact nextFactor_interval e.law e.coal_pos e.time_nonneg
      (he e (by simp)) (ih (fun f hf => he f (by simp [hf])))

theorem edgePass_lower (L : RateLaw n) {t rhi : ℝ} (ht : 0 ≤ t)
    (hr : ∀ i, L.rate i ≤ rhi) :
    Real.exp (-rhi * t) ≤ edgePass L t := by
  apply const_le_mean L
  intro i
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (neg_le_neg (hr i)) ht

def pathTime {n : ℕ} : List (Edge n) → ℝ
  | [] => 0
  | e :: es => e.time + pathTime es

theorem pathAttenuation_lower (es : List (Edge n)) {rhi : ℝ}
    (hr : ∀ e ∈ es, ∀ i, e.law.rate i ≤ rhi) :
    Real.exp (-rhi * pathTime es) ≤ pathAttenuation es := by
  induction es with
  | nil => norm_num [pathTime, pathAttenuation]
  | cons e es ih =>
    have he := edgePass_lower e.law e.time_nonneg (hr e (by simp))
    have hs := ih (fun f hf => hr f (by simp [hf]))
    have hmul := mul_le_mul he hs (Real.exp_pos _).le (edgePass_pos e.law e.time).le
    simpa only [pathTime, pathAttenuation, edgeAttenuation, mul_add, Real.exp_add] using hmul

theorem pairExpectation_lower (left right ancestry : List (Edge n))
    {root rhi lo : ℝ} (hlo : 0 ≤ lo)
    (hF : lo ≤ ancestralFactor ancestry root)
    (hl : ∀ e ∈ left, ∀ i, e.law.rate i ≤ rhi)
    (hr : ∀ e ∈ right, ∀ i, e.law.rate i ≤ rhi) :
    Real.exp (-rhi * (pathTime left + pathTime right)) * lo ≤
      pairExpectation left right ancestry root := by
  have hleft := pathAttenuation_lower left hl
  have hright := pathAttenuation_lower right hr
  have hp := mul_le_mul hleft hright (Real.exp_pos _).le (pathAttenuation_pos left).le
  have h := mul_le_mul hp hF hlo (mul_pos (pathAttenuation_pos left) (pathAttenuation_pos right)).le
  simpa only [pair_factorization, mul_add, Real.exp_add] using h

/-- Quantitative gain valid for any known upper bound K on the ancestral factor. -/
theorem nextFactor_scaled_lower (L : RateLaw n) {c t F K : ℝ}
    (hc : 0 < c) (ht : 0 ≤ t) (hF : 0 ≤ F) (hK : 0 < K) (hFK : F ≤ K) :
    (edgePass L t) ^ 2 * F *
      (Real.exp (-c * t) + (1 - Real.exp (-c * t)) / K) ≤ nextFactor L c t F := by
  have hs : Real.exp (-c * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hfdiv : F / K ≤ 1 := (div_le_one hK).mpr hFK
  have hmul := mul_le_mul_of_nonneg_right hfdiv
    (by linarith : 0 ≤ 1 - Real.exp (-c * t))
  have hsmall : F * (Real.exp (-c * t) + (1 - Real.exp (-c * t)) / K) ≤
      (1 - Real.exp (-c * t)) + Real.exp (-c * t) * F := by
    calc
      _ = Real.exp (-c * t) * F + (F / K) * (1 - Real.exp (-c * t)) := by ring
      _ ≤ Real.exp (-c * t) * F + 1 * (1 - Real.exp (-c * t)) := add_le_add_right hmul _
      _ = _ := by ring
  have hh := mul_le_mul_of_nonneg_left hsmall (sq_nonneg (edgePass L t))
  calc
    _ = (edgePass L t) ^ 2 *
        (F * (Real.exp (-c * t) + (1 - Real.exp (-c * t)) / K)) := by ring
    _ ≤ _ := hh
    _ ≤ _ := mixture_floor L hc ht hF

theorem edgeLength_quantitative (L : RateLaw n) {c t F K : ℝ}
    (hc : 0 < c) (ht : 0 ≤ t) (hF : 0 < F) (hK : 0 < K) (hFK : F ≤ K) :
    (1 / 2 : ℝ) * Real.log (Real.exp (-c * t) + (1 - Real.exp (-c * t)) / K) ≤
      edgeLength (edgePass L t) (nextFactor L c t F) F := by
  have hs : Real.exp (-c * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hg := edgePass_pos L t
  have hbase : 0 < (edgePass L t) ^ 2 * F := mul_pos (sq_pos_of_pos hg) hF
  have hgain : 0 < Real.exp (-c * t) + (1 - Real.exp (-c * t)) / K := by
    exact add_pos_of_pos_of_nonneg (Real.exp_pos _)
      (div_nonneg (by linarith) hK.le)
  have hle := nextFactor_scaled_lower L hc ht hF.le hK hFK
  have hl := Real.log_le_log (mul_pos hbase hgain) hle
  rw [Real.log_mul hbase.ne' hgain.ne'] at hl
  have he := twice_edgeLength (child := nextFactor L c t F) hg hF
  linarith

/-- The literal uniform effective-edge bound used in the data theorem. -/
theorem uniform_internal_lower (L : RateLaw n) {c t F clo chi rlo f : ℝ}
    (hclo : 0 < clo) (hc : clo ≤ c) (hchi : 0 < chi) (hrlo : 0 < rlo)
    (hf : 0 < f) (ht : f ≤ t) (hF : 0 < F)
    (hFU : F ≤ chi / (chi + 2 * rlo)) :
    (1 / 2 : ℝ) * Real.log (1 + (2 * rlo / chi) * (1 - Real.exp (-clo * f))) ≤
      edgeLength (edgePass L t) (nextFactor L c t F) F := by
  have hc0 : 0 < c := hclo.trans_le hc
  have ht0 : 0 ≤ t := (hf.trans_le ht).le
  have hd : 0 < chi + 2 * rlo := by linarith
  have hU : 0 < chi / (chi + 2 * rlo) := div_pos hchi hd
  have hbase := edgeLength_quantitative L hc0 ht0 hF hU hFU
  have halg : Real.exp (-c * t) + (1 - Real.exp (-c * t)) /
      (chi / (chi + 2 * rlo)) =
      1 + (2 * rlo / chi) * (1 - Real.exp (-c * t)) := by
    field_simp [hchi.ne', hd.ne']
    <;> ring
  rw [halg] at hbase
  have hexp : Real.exp (-c * t) ≤ Real.exp (-clo * f) := by
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul hc ht hf.le hc0.le
    nlinarith
  have hcoef : 0 ≤ 2 * rlo / chi := by positivity
  have hgain : 1 + (2 * rlo / chi) * (1 - Real.exp (-clo * f)) ≤
      1 + (2 * rlo / chi) * (1 - Real.exp (-c * t)) := by
    have hh := mul_le_mul_of_nonneg_left (sub_le_sub_left hexp 1) hcoef
    linarith
  have he1 : Real.exp (-clo * f) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hg0 : 0 < 1 + (2 * rlo / chi) * (1 - Real.exp (-clo * f)) := by
    have hh := mul_nonneg hcoef (by linarith : 0 ≤ 1 - Real.exp (-clo * f))
    linarith
  have hlog := Real.log_le_log hg0 hgain
  have hhalf := mul_le_mul_of_nonneg_left hlog (by norm_num : (0 : ℝ) ≤ 1 / 2)
  exact hhalf.trans hbase

theorem uniform_pair_lower (left right ancestry : List (Edge n))
    {root rhi lo D : ℝ} (hrhi : 0 ≤ rhi) (hlo : 0 ≤ lo)
    (hF : lo ≤ ancestralFactor ancestry root)
    (hl : ∀ e ∈ left, ∀ i, e.law.rate i ≤ rhi)
    (hr : ∀ e ∈ right, ∀ i, e.law.rate i ≤ rhi)
    (hD : pathTime left + pathTime right ≤ D) :
    Real.exp (-rhi * D) * lo ≤ pairExpectation left right ancestry root := by
  have hx : Real.exp (-rhi * D) ≤ Real.exp (-rhi * (pathTime left + pathTime right)) := by
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left hD hrhi
    linarith
  exact (mul_le_mul_of_nonneg_right hx hlo).trans (pairExpectation_lower left right ancestry hlo hF hl hr)

end RandomRatesChallenge

/- Source module: RandomRates.Sampling -/
namespace RandomRatesChallenge

open scoped BigOperators

/-- The radius uses the minimum true correlation, not the unknown individual q. -/
theorem log_stability {rho eps q observed : ℝ} (hrho : 0 < rho)
    (heps : 0 ≤ eps) (hq : rho ≤ q)
    (herr : |observed - q| ≤ rho * (1 - Real.exp (-eps))) :
    0 < observed ∧ |Real.log observed - Real.log q| ≤ eps := by
  have hq0 : 0 < q := hrho.trans_le hq
  have hem := Real.exp_pos (-eps)
  have hep := Real.exp_pos eps
  have hem1 : Real.exp (-eps) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hscale := mul_le_mul_of_nonneg_right hq
    (by linarith : 0 ≤ 1 - Real.exp (-eps))
  have habs := abs_le.mp herr
  have hlo : q * Real.exp (-eps) ≤ observed := by nlinarith
  have hexp : 2 ≤ Real.exp eps + Real.exp (-eps) := by
    linarith [Real.add_one_le_exp eps, Real.add_one_le_exp (-eps)]
  have hplus := mul_le_mul_of_nonneg_left hexp hq0.le
  have hhi : observed ≤ q * Real.exp eps := by nlinarith
  have hobs : 0 < observed := (mul_pos hq0 hem).trans_le hlo
  have hloglo := Real.log_le_log (mul_pos hq0 hem) hlo
  have hloghi := Real.log_le_log hobs hhi
  rw [Real.log_mul hq0.ne' hem.ne', Real.log_exp] at hloglo
  rw [Real.log_mul hq0.ne' hep.ne', Real.log_exp] at hloghi
  refine ⟨hobs, abs_le.mpr ⟨?_, ?_⟩⟩ <;> linarith

theorem four_point_stability {a b c d A B C D gap eps : ℝ}
    (hgap : a + b + gap ≤ c + d) (heps : 4 * eps < gap)
    (hA : |A - a| ≤ eps) (hB : |B - b| ≤ eps)
    (hC : |C - c| ≤ eps) (hD : |D - d| ≤ eps) :
    A + B < C + D := by
  rcases abs_le.mp hA with ⟨hA1, hA2⟩
  rcases abs_le.mp hB with ⟨hB1, hB2⟩
  rcases abs_le.mp hC with ⟨hC1, hC2⟩
  rcases abs_le.mp hD with ⟨hD1, hD2⟩
  linarith

theorem finiteProb_mono {Ω : Type*} [Fintype Ω] (p : Ω → ℝ)
    (hp : ∀ x, 0 ≤ p x) {A B : Ω → Prop} (h : ∀ x, A x → B x) :
    finiteProb p A ≤ finiteProb p B := by
  classical
  unfold finiteProb
  apply Finset.sum_le_sum
  intro x _
  by_cases ha : A x
  · simp [ha, h x ha]
  · by_cases hb : B x
    · simp [ha, hb, hp x]
    · simp [ha, hb]

theorem finite_union_bound {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (A : ι → Ω → Prop) :
    finiteProb p (fun x => ∃ i, A i x) ≤ ∑ i, finiteProb p (A i) := by
  classical
  unfold finiteProb
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : ∃ i, A i x
  · rcases hx with ⟨i, hi⟩
    have hh := Finset.single_le_sum
      (s := (Finset.univ : Finset ι)) (a := i)
      (f := fun j => if A j x then p x else 0)
      (fun j _ => by split_ifs <;> first | exact hp x | positivity)
      (Finset.mem_univ i)
    rw [ite_eq_left (show ∃ j, A j x from ⟨i, hi⟩)]
    simpa [hi] using hh
  · simp only [hx, ite_false]
    exact Finset.sum_nonneg (fun j _ => by split_ifs <;> first | exact hp x | positivity)

/-- Generic probability transfer from coordinate bounds. Concentration.lean
derives the weighted Hoeffding instance from independent bounded locus variables. -/
theorem failure_from_coordinate_tails {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (bad : Ω → Prop) (A : ι → Ω → Prop)
    {B : ℝ} (hcover : ∀ x, bad x → ∃ i, A i x)
    (htails : ∀ i, finiteProb p (A i) ≤ B) :
    finiteProb p bad ≤ (Fintype.card ι : ℝ) * B := by
  calc
    finiteProb p bad ≤ finiteProb p (fun x => ∃ i, A i x) := finiteProb_mono p hp hcover
    _ ≤ ∑ i, finiteProb p (A i) := finite_union_bound p hp A
    _ ≤ ∑ _i : ι, B := Finset.sum_le_sum (fun i _ => htails i)
    _ = _ := by simp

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
  classical
  have hunit (i : ι) : HasSubgaussianMGF
      (fun ω => X i ω - ∫ x, X i x ∂μ) (1 / 4 : ℝ≥0) μ := by
    have h := hasSubgaussianMGF_of_mem_Icc (a := (0 : ℝ)) (b := 1)
      (hm i) (hb i)
    have hc : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) = 1 / 4 := by norm_num
    rw [hc] at h
    exact h
  have hind : iIndepFun
      (fun i ω => a i * (X i ω - ∫ x, X i x ∂μ)) μ := by
    simpa only [Function.comp_def] using
      hi.comp (fun i y => a i * (y - ∫ x, X i x ∂μ))
        (fun _ => by fun_prop)
  exact HasSubgaussianMGF.sum_of_iIndepFun hind
    (s := Finset.univ) (fun i _ => (hunit i).const_mul (a i))

theorem weighted_hoeffding (X : ι → Ω → ℝ) (a : ι → ℝ)
    (hi : iIndepFun X μ) (hm : ∀ i, AEMeasurable (X i) μ)
    (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (ha : 0 < ∑ i, a i ^ 2) {eps : ℝ} (heps : 0 ≤ eps) :
    μ.real {ω | eps ≤ |∑ i, a i * (X i ω - ∫ x, X i x ∂μ)|} ≤
      2 * Real.exp (-2 * eps ^ 2 / (∑ i, a i ^ 2)) := by
  classical
  let Y : Ω → ℝ := fun ω => ∑ i, a i * (X i ω - ∫ x, X i x ∂μ)
  let c : ℝ≥0 := ∑ i, NNReal.mk (a i ^ 2) (sq_nonneg (a i)) * (1 / 4)
  have hY : HasSubgaussianMGF Y c μ :=
    weighted_centered_subgaussian X a hi hm hb
  have hc : (c : ℝ) = (∑ i, a i ^ 2) / 4 := by
    simp [c, div_eq_mul_inv, Finset.sum_mul]
  have hexp : -eps ^ 2 / (2 * (c : ℝ)) =
      -2 * eps ^ 2 / (∑ i, a i ^ 2) := by
    rw [hc]
    field_simp [ne_of_gt ha]
    <;> ring
  have hplus := hY.measure_ge_le heps
  have hminus := hY.neg.measure_ge_le heps
  rw [hexp] at hplus hminus
  have hcover : {ω | eps ≤ |Y ω|} ⊆
      {ω | eps ≤ Y ω} ∪ {ω | eps ≤ (-Y) ω} := by
    intro ω hω
    by_cases hy : 0 ≤ Y ω
    · exact Or.inl (by simpa [abs_of_nonneg hy] using hω)
    · exact Or.inr (by simpa [abs_of_neg (lt_of_not_ge hy)] using hω)
  calc
    μ.real {ω | eps ≤ |∑ i, a i * (X i ω - ∫ x, X i x ∂μ)|} =
        μ.real {ω | eps ≤ |Y ω|} := rfl
    _ ≤ μ.real ({ω | eps ≤ Y ω} ∪ {ω | eps ≤ (-Y) ω}) :=
      measureReal_mono hcover
    _ ≤ μ.real {ω | eps ≤ Y ω} + μ.real {ω | eps ≤ (-Y) ω} :=
      measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-2 * eps ^ 2 / (∑ i, a i ^ 2)) := by linarith

theorem normalized_weight_squares (w : ι → ℝ) :
    (∑ i, (w i / (∑ j, w j)) ^ 2) =
      (∑ i, w i ^ 2) / (∑ i, w i) ^ 2 := by
  simp_rw [div_pow]
  exact (Finset.sum_div _ _ _).symm

theorem weighted_hoeffding_effective_loci (X : ι → Ω → ℝ) (w : ι → ℝ)
    (hi : iIndepFun X μ) (hm : ∀ i, AEMeasurable (X i) μ)
    (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hw : (∑ i, w i) ≠ 0) (hw2 : 0 < ∑ i, w i ^ 2)
    {eps : ℝ} (heps : 0 ≤ eps) :
    μ.real {ω | eps ≤
      |∑ i, (w i / (∑ j, w j)) * (X i ω - ∫ x, X i x ∂μ)|} ≤
      2 * Real.exp (-2 * eps ^ 2 * ((∑ i, w i) ^ 2 / (∑ i, w i ^ 2))) := by
  have hn : 0 < ∑ i, (w i / (∑ j, w j)) ^ 2 := by
    rw [normalized_weight_squares]
    exact div_pos hw2 (sq_pos_of_ne_zero hw)
  have h := weighted_hoeffding X (fun i => w i / (∑ j, w j)) hi hm hb hn heps
  rw [normalized_weight_squares] at h
  have he : -2 * eps ^ 2 / ((∑ i, w i ^ 2) / (∑ i, w i) ^ 2) =
      -2 * eps ^ 2 * ((∑ i, w i) ^ 2 / (∑ i, w i ^ 2)) := by
    field_simp [hw, ne_of_gt hw2]
    <;> ring
  rwa [he] at h

/-- No independence between different taxon pairs is required. -/
theorem weighted_hoeffding_union {κ : Type*} [Fintype κ]
    (X : κ → ι → Ω → ℝ) (a : ι → ℝ)
    (hi : ∀ j, iIndepFun (X j) μ) (hm : ∀ j i, AEMeasurable (X j i) μ)
    (hb : ∀ j i, ∀ᵐ ω ∂μ, X j i ω ∈ Set.Icc (0 : ℝ) 1)
    (ha : 0 < ∑ i, a i ^ 2) {eps : ℝ} (heps : 0 ≤ eps) :
    μ.real {ω | ∃ j, eps ≤ |∑ i, a i * (X j i ω - ∫ x, X j i x ∂μ)|} ≤
      (Fintype.card κ : ℝ) *
        (2 * Real.exp (-2 * eps ^ 2 / (∑ i, a i ^ 2))) := by
  classical
  let E : κ → Set Ω := fun j =>
    {ω | eps ≤ |∑ i, a i * (X j i ω - ∫ x, X j i x ∂μ)|}
  have heq : {ω | ∃ j, eps ≤ |∑ i, a i * (X j i ω - ∫ x, X j i x ∂μ)|} =
      ⋃ j, E j := by
    ext ω
    simp [E]
  rw [heq]
  calc
    μ.real (⋃ j, E j) ≤ ∑ j, μ.real (E j) := measureReal_iUnion_fintype_le E
    _ ≤ ∑ _j : κ, 2 * Real.exp (-2 * eps ^ 2 / (∑ i, a i ^ 2)) :=
      Finset.sum_le_sum (fun j _ => weighted_hoeffding (X j) a (hi j) (hm j) (hb j) ha heps)
    _ = _ := by simp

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
  classical
  have hdiff (ω : Ω) :
      (1 - (4 / 3 : ℝ) * ∑ i, (w i / (∑ j, w j)) * X i ω) -
       (1 - (4 / 3 : ℝ) * ∑ i, (w i / (∑ j, w j)) * (∫ x, X i x ∂μ)) =
      -(4 / 3 : ℝ) *
        (∑ i, (w i / (∑ j, w j)) * (X i ω - ∫ x, X i x ∂μ)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    ring
  have heq : {ω | eta ≤
      |(1 - (4 / 3 : ℝ) * ∑ i, (w i / (∑ j, w j)) * X i ω) -
       (1 - (4 / 3 : ℝ) * ∑ i, (w i / (∑ j, w j)) * (∫ x, X i x ∂μ))|} =
      {ω | 3 * eta / 4 ≤
        |∑ i, (w i / (∑ j, w j)) * (X i ω - ∫ x, X i x ∂μ)|} := by
    ext ω
    simp only [Set.mem_setOf_eq, hdiff, abs_mul]
    norm_num
    constructor <;> intro h <;> linarith
  rw [heq]
  have h := weighted_hoeffding_effective_loci X w hi hm hb hw hw2
    (eps := 3 * eta / 4) (by positivity)
  have he : -2 * (3 * eta / 4) ^ 2 = -(9 / 8 : ℝ) * eta ^ 2 := by ring
  rwa [he] at h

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
  simp [shiftedDistance, hij]

theorem shiftedDistance_diag (d : ι → ι → ℝ) (s : ι → ℝ) (i : ι) :
    shiftedDistance d s i i = d i i := by
  simp [shiftedDistance]
  <;> ring

theorem nj_row_shift (d : ι → ι → ℝ) (s : ι → ℝ) (i : ι) :
    njRow (shiftedDistance d s) i =
      njRow d i + ((Fintype.card ι : ℝ) - 2) * s i + ∑ j, s j := by
  classical
  simp [njRow, shiftedDistance, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, nsmul_eq_mul]
  <;> ring

theorem nj_q_shift (d : ι → ι → ℝ) (s : ι → ℝ)
    {i j : ι} (hij : i ≠ j) :
    njQ (shiftedDistance d s) i j = njQ d i j - 2 * ∑ k, s k := by
  unfold njQ
  rw [nj_row_shift, nj_row_shift, shiftedDistance_of_ne d s hij]
  ring

theorem nj_reduction_shift (d : ι → ι → ℝ) (s : ι → ℝ)
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    njReduced (shiftedDistance d s) i j k = njReduced d i j k + s k := by
  unfold njReduced
  rw [shiftedDistance_of_ne d s hik, shiftedDistance_of_ne d s hjk,
    shiftedDistance_of_ne d s hij]
  ring

theorem pendant_shift_preserves_error (d observed : ι → ι → ℝ)
    (s : ι → ℝ) (i j : ι) :
    |shiftedDistance observed s i j - shiftedDistance d s i j| =
      |observed i j - d i j| := by
  congr 1
  unfold shiftedDistance
  ring

end RandomRatesChallenge

end
