import Mathlib

namespace GeneWeights
open scoped BigOperators
noncomputable section

/-- The three resolutions ab|cd, ac|bd, ad|bc of an unrooted quartet. -/
abbrev Topology := Fin 3

/-- u=1-exp(-d), the quartet MSC signal at the branch. -/
def mscProb (u : ℝ) (t g : Topology) : ℝ :=
  (1-u)/3 + if g=t then u else 0

/-- A symmetric gene-topology error channel: reliability r, otherwise uniform. -/
def errorProb (r : ℝ) (g j : Topology) : ℝ :=
  (1-r)/3 + if j=g then r else 0

def observedProb (r u : ℝ) (t j : Topology) : ℝ :=
  ∑ g : Topology, mscProb u t g * errorProb r g j

def factor (r u : ℝ) (t j : Topology) : ℝ :=
  if j=t then 1+2*u*r else 1-u*r

/-- Exact model weight; not asserted to be a new likelihood formula. -/
def logWeight (r u : ℝ) : ℝ :=
  Real.log (1+2*u*r) - Real.log (1-u*r)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A locus class may occur any finite number of times with each observed call. -/
abbrev Panel (ι : Type*) := ι → Topology → ℕ

def Qualities (r : ι → ℝ) : Prop := ∀ i, 0 ≤ r i ∧ r i ≤ 1

def likelihood (r : ι → ℝ) (u : ℝ) (n : Panel ι) (t : Topology) : ℝ :=
  ∏ i, ∏ j : Topology, observedProb (r i) u t j ^ n i j

def evidence (r : ι → ℝ) (u : ℝ) (n : Panel ι) (t : Topology) : ℝ :=
  ∏ i, ∏ j : Topology, factor (r i) u t j ^ n i j

def normalizer (n : Panel ι) : ℝ :=
  ∏ i, ∏ j : Topology, (3 : ℝ) ^ n i j

def score (w : ι → ℝ) (n : Panel ι) (t : Topology) : ℝ :=
  ∑ i, w i * n i t

/-- Finite expectation of the weighted count for s, given true topology t and
m_i independent loci of each class. Linearity uses only these one-locus marginals. -/
def expectedScore (w r : ι → ℝ) (u : ℝ) (m : ι → ℕ) (t s : Topology) : ℝ :=
  ∑ i, (m i : ℝ) * ∑ j : Topology,
    observedProb (r i) u t j * (if j=s then w i else 0)

def baseline (r : ι → ℝ) (u : ℝ) (n : Panel ι) : ℝ :=
  ∑ i, ∑ j : Topology, (n i j : ℝ) * Real.log (1-u*r i)

def Winner (v : Topology → ℝ) (t : Topology) : Prop := ∀ j, v j ≤ v t

/-- Equality of maximizing sets, including ties, for every ILS level and every
finite repeated-class panel. This is NOT a claim about one fixed finite panel. -/
def Portable (w r : ι → ℝ) : Prop :=
  ∀ u : ℝ, 0 < u → u < 1 → ∀ n : Panel ι, ∀ t : Topology,
    Winner (score w n) t ↔ Winner (likelihood r u n) t

/-- The same portability requirement restricted to a nonempty open signal interval. -/
def PortableOn (w r : ι → ℝ) (lo hi : ℝ) : Prop :=
  ∀ u : ℝ, lo < u → u < hi → ∀ n : Panel ι, ∀ t : Topology,
    Winner (score w n) t ↔ Winner (likelihood r u n) t

/-- Exactly the class characterized by the main theorem, including uninformative loci. -/
def UniformInformative (w r : ι → ℝ) : Prop :=
  (∀ i, r i = 0 ↔ w i = 0) ∧
  (∀ i j, 0 < r i → 0 < r j → r i = r j ∧ w i = w j)

def pairPanel (i j : ι) (m n : ℕ) : Panel ι :=
  fun k t => if t=0 then (if k=i then m else 0)
    else if t=1 then (if k=j then n else 0) else 0

/-- Fixed positive-reliability three-gene witness. -/
def witnessReliability : Fin 3 → ℝ := ![3/4, 2/5, 2/5]
def returningReliability : Fin 3 → ℝ := ![81/100, 2/5, 2/5]
def witnessCall : Fin 3 → Topology := ![0,1,1]
def witnessPanel (k : ℕ) : Panel (Fin 3) :=
  fun i t => if t = witnessCall i then k else 0

def posterior (r : ι → ℝ) (u : ℝ) (n : Panel ι) (t : Topology) : ℝ :=
  likelihood r u n t / ∑ j : Topology, likelihood r u n j

end
end GeneWeights

open scoped BigOperators Topology
namespace GeneWeightsChallenge
open GeneWeights

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem observed_formula (r u : ℝ) (t j : Topology) :
    observedProb r u t j = factor r u t j / 3 := by
  sorry

theorem log_likelihood (r : ι → ℝ) (hr : Qualities r) (u : ℝ)
    (hu0 : 0 < u) (hu1 : u < 1) (n : Panel ι) (t : Topology) :
    Real.log (likelihood r u n t) =
      (baseline r u n - Real.log (normalizer n)) +
        score (fun i => logWeight (r i) u) n t := by
  sorry

theorem likelihood_order (r : ι → ℝ) (hr : Qualities r) (u : ℝ)
    (hu0 : 0 < u) (hu1 : u < 1) (n : Panel ι) (s t : Topology) :
    likelihood r u n s ≤ likelihood r u n t ↔
      score (fun i => logWeight (r i) u) n s ≤ score (fun i => logWeight (r i) u) n t := by
  sorry

theorem population_score_gap (w r : ι → ℝ) (u : ℝ) (m : ι → ℕ)
    (t s : Topology) (hst : s ≠ t) :
    expectedScore w r u m t t - expectedScore w r u m t s =
      u * ∑ i, (m i : ℝ)*w i*r i := by
  sorry

theorem population_score_gap_pos (w r : ι → ℝ) (u : ℝ) (m : ι → ℕ)
    (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, 0 ≤ r i) (hu : 0 < u)
    (hex : ∃ i, 0 < m i ∧ 0 < w i ∧ 0 < r i)
    (t s : Topology) (hst : s ≠ t) :
    expectedScore w r u m t s < expectedScore w r u m t t := by
  sorry

theorem ratios_from_integer_panels (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : ∀ m n : ℕ, (m : ℝ)*a ≤ n*b ↔ (m : ℝ)*c ≤ n*d) :
    a/b = c/d := by
  sorry

theorem portability_iff (w r : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hr : Qualities r) :
    Portable w r ↔ UniformInformative w r := by
  sorry

theorem proportional_rigidity_on (a b k lo hi : ℝ)
    (ha0 : 0 < a) (ha1 : a ≤ 1) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hlo : 0 ≤ lo) (hhi : hi ≤ 1) (hspan : lo < hi)
    (h : ∀ u : ℝ, lo < u → u < hi → logWeight a u = k*logWeight b u) :
    a=b ∧ k=1 := by
  sorry

theorem portability_interval_iff (w r : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hr : Qualities r) (lo hi : ℝ) (hlo : 0 ≤ lo) (hhi : hi ≤ 1)
    (hspan : lo < hi) : PortableOn w r lo hi ↔ UniformInformative w r := by
  sorry

theorem interval_decision_change (r : ι → ℝ) (hr : Qualities r)
    (lo hi : ℝ) (hlo : 0 ≤ lo) (hhi : hi ≤ 1) (hspan : lo < hi)
    (i j : ι) (hri : 0 < r i) (hrj : 0 < r j) (hne : r i ≠ r j) :
    ∃ u v : ℝ, ∃ n : Panel ι, ∃ t : Topology,
      lo < u ∧ u < hi ∧ lo < v ∧ v < hi ∧
      ¬(Winner (likelihood r u n) t ↔ Winner (likelihood r v n) t) := by
  sorry

theorem three_gene_reversal :
    (∀ t : Topology, t ≠ 1 →
      likelihood witnessReliability (1/2) (witnessPanel 1) t <
        likelihood witnessReliability (1/2) (witnessPanel 1) 1) ∧
    (∀ t : Topology, t ≠ 0 →
      likelihood witnessReliability (19/20) (witnessPanel 1) t <
        likelihood witnessReliability (19/20) (witnessPanel 1) 0) := by
  sorry

theorem witness_no_common_weights (w : Fin 3 → ℝ) :
    ¬((∀ t : Topology, Winner (score w (witnessPanel 1)) t ↔
        Winner (likelihood witnessReliability (1/2) (witnessPanel 1)) t) ∧
      (∀ t : Topology, Winner (score w (witnessPanel 1)) t ↔
        Winner (likelihood witnessReliability (19/20) (witnessPanel 1)) t)) := by
  sorry

theorem witness_difference (u : ℝ) :
    likelihood witnessReliability u (witnessPanel 1) 0 -
      likelihood witnessReliability u (witnessPanel 1) 1 =
        u*(24*u^2-16*u-5)/900 := by
  sorry

theorem returning_winner :
    (∀ t : Topology, t ≠ 0 →
      likelihood returningReliability (1/20) (witnessPanel 1) t <
        likelihood returningReliability (1/20) (witnessPanel 1) 0) ∧
    (∀ t : Topology, t ≠ 1 →
      likelihood returningReliability (1/4) (witnessPanel 1) t <
        likelihood returningReliability (1/4) (witnessPanel 1) 1) ∧
    (∀ t : Topology, t ≠ 0 →
      likelihood returningReliability (3/4) (witnessPanel 1) t <
        likelihood returningReliability (3/4) (witnessPanel 1) 0) := by
  sorry

theorem returning_difference (u : ℝ) :
    likelihood returningReliability u (witnessPanel 1) 0 -
      likelihood returningReliability u (witnessPanel 1) 1 =
        u*(648*u^2-400*u+25)/22500 := by
  sorry

theorem witness_low_posterior (k : ℕ) :
    posterior witnessReliability (1/2) (witnessPanel k) 1 =
      1/(1+(32/35 : ℝ)^k+(16/49 : ℝ)^k) := by
  sorry

theorem witness_high_posterior (k : ℕ) :
    posterior witnessReliability (19/20) (witnessPanel k) 0 =
      1/(1+(89056/93217 : ℝ)^k+(22103/186434 : ℝ)^k) := by
  sorry

theorem witness_posterior_bounds (k : ℕ) :
    1-posterior witnessReliability (1/2) (witnessPanel k) 1 ≤ 2*(32/35 : ℝ)^k ∧
    1-posterior witnessReliability (19/20) (witnessPanel k) 0 ≤ 2*(89056/93217 : ℝ)^k := by
  sorry

theorem arbitrarily_decisive (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧
      1-ε < posterior witnessReliability (1/2) (witnessPanel k) 1 ∧
      1-ε < posterior witnessReliability (19/20) (witnessPanel k) 0 := by
  sorry

end GeneWeightsChallenge
