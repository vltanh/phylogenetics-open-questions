import PosteriorEdge.Main

/-! Canonical finite definitions for the paper. No analytic limit theorem is encoded here. -/
noncomputable section
namespace PosteriorEdgeChallenge
open scoped BigOperators

local instance classicalDecidableEq (α : Type*) : DecidableEq α :=
  Classical.decEq α

abbrev Vec4 := Fin 4 → ℝ
abbrev Rates := Fin 3 → ℝ

def spin (b : Bool) : ℝ := if b then 1 else -1
def rep : Fin 4 → Fin 3 → Bool :=
  ![![true,true,true], ![true,true,false],
    ![true,false,true], ![true,false,false]]
def sign (j : Fin 4) (i : Fin 3) : ℝ := spin (rep j i)
def state (j : Fin 4) (o : Bool) (i : Fin 3) : Bool :=
  if o then rep j i else !(rep j i)

def denominator (r : Rates) (j : Fin 4) : ℝ :=
  1 + r 0*r 1*sign j 1 + r 0*r 2*sign j 2
    + r 1*r 2*sign j 1*sign j 2
def numerator (r : Rates) (j : Fin 4) : ℝ :=
  r 0 + r 1*sign j 1 + r 2*sign j 2
    + r 0*r 1*r 2*sign j 1*sign j 2
def rootMean (r : Rates) (j : Fin 4) : ℝ :=
  numerator r j / denominator r j
def latentWeight (r : Rates) (j : Fin 4) (o h : Bool) : ℝ :=
  (1 + r 0*spin h*spin o*sign j 0) *
  (1 + r 1*spin h*spin o*sign j 1) *
  (1 + r 2*spin h*spin o*sign j 2) / 16
def patternProbability (r : Rates) (j : Fin 4) (o : Bool) : ℝ :=
  ∑ h : Bool, latentWeight r j o h

def leafMean (d : Vec4) (i : Fin 3) : ℝ := ∑ j, d j*sign j i
def posteriorMean (r : Rates) (d : Vec4) : ℝ := ∑ j, d j*rootMean r j
def cubicCoefficient (r : Rates) : ℝ :=
  (rootMean r 0-rootMean r 1-rootMean r 2+rootMean r 3)/4

def fittedFrequency (r : Rates) (d : Vec4) (j : Fin 4) (o : Bool) : ℝ :=
  (denominator r j/4 + spin o*d j)/2
def posteriorCell (r : Rates) (j : Fin 4) (o : Bool)
    (i : Fin 3) (a b : Bool) : ℝ :=
  if state j o i = b then (1 + spin a*spin o*rootMean r j)/2 else 0
def observedCell (r : Rates) (d : Vec4) (i : Fin 3) (a b : Bool) : ℝ :=
  ∑ j, ∑ o : Bool, fittedFrequency r d j o * posteriorCell r j o i a b
def expectedCell (r : Rates) (i : Fin 3) (a b : Bool) : ℝ :=
  (1 + spin a*spin b*r i)/4
def pearson (r : Rates) (d : Vec4) : ℝ :=
  ∑ i, ∑ a : Bool, ∑ b : Bool,
    (observedCell r d i a b - expectedCell r i a b)^2 / expectedCell r i a b
def reducedPearson (r : Rates) (d : Vec4) : ℝ :=
  ∑ i, ((posteriorMean r d)^2 + (leafMean d i)^2 -
    2*r i*posteriorMean r d*leafMean d i)/(1-(r i)^2)

def quad4 (A : Matrix (Fin 4) (Fin 4) ℝ) (z : Vec4) : ℝ :=
  ∑ i, ∑ j, z i * A i j * z j
def halfCov : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1,1/4,1/4,1/4; 1/4,1,1/4,1/4;
     1/4,1/4,1,1/4; 1/4,1/4,1/4,1]
def halfPearson : Matrix (Fin 4) (Fin 4) ℝ :=
  !![67/49,5/147,5/147,-16/147;
     5/147,67/49,5/147,-16/147;
     5/147,5/147,67/49,-16/147;
     -16/147,-16/147,-16/147,4/49]
def halfCovInv : Matrix (Fin 4) (Fin 4) ℝ :=
  !![8/7,-4/21,-4/21,-4/21; -4/21,8/7,-4/21,-4/21;
     -4/21,-4/21,8/7,-4/21; -4/21,-4/21,-4/21,8/7]
def walsh (d : Vec4) : Vec4 :=
  ![d 0+d 1+d 2+d 3, d 0+d 1-d 2-d 3,
    d 0-d 1+d 2-d 3, d 0-d 1-d 2+d 3]

def pairedMass {J : Type*} (q : J → ℝ) (j : J) (_o : Bool) : ℝ := q j/2
def sequenceMass {J : Type*} {n : ℕ} (q : J → ℝ) (labels : Fin n → J)
    (orientation : Fin n → Bool) : ℝ :=
  ∏ i, pairedMass q (labels i) (orientation i)
def conditionalMass {J : Type*} {n : ℕ} (q : J → ℝ) (labels : Fin n → J)
    (orientation : Fin n → Bool) : ℝ :=
  sequenceMass q labels orientation /
    ∑ b : Fin n → Bool, sequenceMass q labels b
noncomputable def tailSet {Ω : Type*} [Fintype Ω] (score : Ω → ℝ) (x : Ω) : Finset Ω :=
  Finset.univ.filter fun y => score x ≤ score y
noncomputable def rejectionSet {Ω : Type*} [Fintype Ω] (score : Ω → ℝ) (k : ℕ) : Finset Ω :=
  Finset.univ.filter fun x => (tailSet score x).card ≤ k

def flipEquiv (I : Type*) : (I → Bool) ≃ (I → Bool) where
  toFun x := fun i => !(x i)
  invFun x := fun i => !(x i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

def graphWeight {V E : Type*} [Fintype E] (ends : E → V × V)
    (r : E → ℝ) (x : V → Bool) : ℝ :=
  (1/2) * ∏ e, (1+r e*spin (x (ends e).1)*spin (x (ends e).2))/2

noncomputable def marginalWeight {L H E : Type*} [Fintype H] [Fintype E]
    (ends : E → (L ⊕ H) × (L ⊕ H)) (r : E → ℝ) (x : L → Bool) : ℝ := by
  classical
  exact ∑ h : H → Bool, graphWeight ends r (Sum.elim x h)

def pairedLogLikelihood {J : Type*} [Fintype J] (q d u : J → ℝ) : ℝ :=
  ∑ j, (((q j+d j)/2)*Real.log (u j/2) + ((q j-d j)/2)*Real.log (u j/2))

def correlations (q : Vec4) : Fin 3 → ℝ :=
  ![q 0+q 1-q 2-q 3, q 0-q 1+q 2-q 3, q 0-q 1-q 2+q 3]


def denominatorC (a b c : ℝ) : Vec4 := ![1+a+b+c,1+a-b-c,1-a+b-c,1-a-b+c]
def scalePosterior (a b c : ℝ) (d : Vec4) : ℝ :=
  ∑ j, d j*((a*b/c)+a*sign j 1+b*sign j 2+a*b*sign j 1*sign j 2) /
    denominatorC a b c j
def rationalPearson (a b c : ℝ) (d : Vec4) : ℝ :=
  let v := a*b/c
  let k := scalePosterior a b c d
  (k^2/v+(leafMean d 0)^2-2*k*leafMean d 0)/(1-v) +
  (k^2/v+(leafMean d 1)^2-2*a*k*leafMean d 1/v)/(1-a^2/v) +
  (k^2/v+(leafMean d 2)^2-2*b*k*leafMean d 2/v)/(1-b^2/v)



theorem pattern_probability (r : Rates) (j : Fin 4) (o : Bool) :
    patternProbability r j o = denominator r j/8 := by
  exact PosteriorEdge.pattern_probability r j o

theorem posterior_root_formula (r : Rates) (j : Fin 4) (o : Bool)
    (hD : denominator r j ≠ 0) :
    (∑ h : Bool, spin h*latentWeight r j o h)/patternProbability r j o =
      spin o*rootMean r j := by
  exact PosteriorEdge.posterior_root_formula r j o hD

theorem posterior_cell_bayes (r : Rates) (j : Fin 4) (o : Bool)
    (i : Fin 3) (a b : Bool) (hD : denominator r j ≠ 0) :
    posteriorCell r j o i a b =
      if state j o i = b then latentWeight r j o a / patternProbability r j o else 0 := by
  exact PosteriorEdge.posterior_cell_bayes r j o i a b hD

theorem posterior_cell_expansion (r : Rates) (d : Vec4)
    (hD : ∀ j, denominator r j ≠ 0) (i : Fin 3) (a b : Bool) :
    observedCell r d i a b =
      (1 + spin a*posteriorMean r d + spin b*leafMean d i +
        spin a*spin b*r i)/4 := by
  exact PosteriorEdge.posterior_cell_expansion r d hD i a b

theorem pearson_reduction (r : Rates) (d : Vec4)
    (hr : ∀ i, 0 < r i ∧ r i < 1) :
    pearson r d = reducedPearson r d := by
  exact PosteriorEdge.pearson_reduction r d hr

theorem cubic_coefficient_formula (r : Rates)
    (hD : ∀ j, denominator r j ≠ 0) :
    cubicCoefficient r =
      -2*r 0*r 1*r 2*(1-(r 0)^2)*(1-(r 1)^2)*(1-(r 2)^2) /
        (denominator r 0*denominator r 1*denominator r 2*denominator r 3) := by
  exact PosteriorEdge.cubic_coefficient_formula r hD

theorem cubic_coefficient_negative (r : Rates)
    (hr : ∀ i, 0 < r i ∧ r i < 1) : cubicCoefficient r < 0 := by
  exact PosteriorEdge.cubic_coefficient_negative r hr

theorem pearson_zero_iff_antipodal (r : Rates) (d : Vec4)
    (hr : ∀ i, 0 < r i ∧ r i < 1) :
    pearson r d = 0 ↔ ∀ j, d j = 0 := by
  exact PosteriorEdge.pearson_zero_iff_antipodal r d hr

theorem half_pearson_matrix (d : Vec4) :
    pearson (fun _ => 1/2) d = quad4 halfPearson (walsh d) := by
  exact PosteriorEdge.half_pearson_matrix d

theorem half_covariance_entries (i k : Fin 4) :
    (∑ j : Fin 4, denominator (fun _ => 1/2) j/4 *
      (walsh (fun z => if z = j then 1 else 0) i) *
      (walsh (fun z => if z = j then 1 else 0) k)) = halfCov i k := by
  exact PosteriorEdge.half_covariance_entries i k

theorem half_trace : Matrix.trace (halfPearson * halfCov) = 57/14 := by
  exact PosteriorEdge.half_trace

theorem half_second_trace :
    2*Matrix.trace ((halfPearson*halfCov)*(halfPearson*halfCov)) = 1191/98 := by
  exact PosteriorEdge.half_second_trace

theorem half_moment_mismatch :
    2*Matrix.trace ((halfPearson*halfCov)*(halfPearson*halfCov)) ≠
      2*Matrix.trace (halfPearson*halfCov) := by
  exact PosteriorEdge.half_moment_mismatch

theorem half_cov_inverse : halfCov*halfCovInv = 1 := by
  exact PosteriorEdge.half_cov_inverse

theorem half_whitening (d : Vec4) :
    quad4 halfCovInv (walsh d) =
      16/7*(d 0)^2 + 16/3*((d 1)^2+(d 2)^2+(d 3)^2) := by
  exact PosteriorEdge.half_whitening d

theorem marginal_flip {L H E : Type*} [Fintype H] [Fintype E]
    (ends : E → (L ⊕ H) × (L ⊕ H)) (r : E → ℝ) (x : L → Bool) :
    marginalWeight ends r (flipEquiv L x) = marginalWeight ends r x := by
  exact PosteriorEdge.marginal_flip ends r x

theorem conditional_uniform {J : Type*} {n : ℕ} (q : J → ℝ)
    (hq : ∀ j, 0 < q j) (labels : Fin n → J) (a : Fin n → Bool) :
    conditionalMass q labels a = 1/(2:ℝ)^n := by
  exact PosteriorEdge.conditional_uniform q hq labels a

theorem tail_rank_bound {Ω : Type*} [Fintype Ω] (score : Ω → ℝ) (k : ℕ) :
    (rejectionSet score k).card ≤ k := by
  exact PosteriorEdge.tail_rank_bound score k

theorem exact_conditional_size {J : Type*} {n : ℕ} (q : J → ℝ)
    (hq : ∀ j, 0 < q j) (labels : Fin n → J)
    (score : (Fin n → Bool) → ℝ) (k : ℕ) :
    (∑ a ∈ rejectionSet score k, conditionalMass q labels a) ≤ (k:ℝ)/(2:ℝ)^n := by
  exact PosteriorEdge.exact_conditional_size q hq labels score k

theorem grouped_orientation_count {J : Type*} [Fintype J]
    (n k : J → ℕ) :
    Fintype.card ((j : J) → {s : Finset (Fin (n j)) // s.card = k j}) =
      ∏ j, (n j).choose (k j) := by
  exact PosteriorEdge.grouped_orientation_count n k

theorem grouped_orientation_total {J : Type*} [Fintype J] (n : J → ℕ) :
    Fintype.card ((j : J) → Finset (Fin (n j))) = ∏ j, 2^(n j) := by
  exact PosteriorEdge.grouped_orientation_total n

theorem likelihood_discards_orientation {J : Type*} [Fintype J]
    (q d u : J → ℝ) :
    pairedLogLikelihood q d u = ∑ j, q j*Real.log (u j/2) := by
  exact PosteriorEdge.likelihood_discards_orientation q d u

theorem paired_fit_optimal {J : Type*} [Fintype J] (q d u : J → ℝ)
    (hq : ∀ j, 0 < q j) (hu : ∀ j, 0 < u j)
    (sq : ∑ j, q j = 1) (su : ∑ j, u j = 1) :
    pairedLogLikelihood q d u ≤ pairedLogLikelihood q d q := by
  exact PosteriorEdge.paired_fit_optimal q d u hq hu sq su

theorem pair_fit_reconstruction (q : Vec4) (r : Rates) (hs : ∑ j,q j=1)
    (h01 : r 0*r 1 = correlations q 0)
    (h02 : r 0*r 2 = correlations q 1)
    (h12 : r 1*r 2 = correlations q 2) :
    ∀ j, denominator r j/4 = q j := by
  exact PosteriorEdge.pair_fit_reconstruction q r hs h01 h02 h12

theorem positive_square_root_reconstruction (a b c : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let u := Real.sqrt (a*b/c)
    u*(a/u) = a ∧ u*(b/u) = b ∧ (a/u)*(b/u) = c := by
  exact PosteriorEdge.positive_square_root_reconstruction a b c ha hb hc

theorem reconstructed_rates_interior (a b c : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hva : a*b/c < 1) (hvb : a*c/b < 1) (hvc : b*c/a < 1) :
    let u := Real.sqrt (a*b/c)
    ∀ i : Fin 3, 0 < (![u,a/u,b/u] i) ∧ (![u,a/u,b/u] i) < 1 := by
  exact PosteriorEdge.reconstructed_rates_interior a b c ha hb hc hva hvb hvc

theorem rational_evaluation (r : Rates) (d : Vec4)
    (hr : ∀ i, 0 < r i ∧ r i < 1) :
    pearson r d = rationalPearson (r 0*r 1) (r 0*r 2) (r 1*r 2) d := by
  exact PosteriorEdge.rational_evaluation r d hr

end PosteriorEdgeChallenge
