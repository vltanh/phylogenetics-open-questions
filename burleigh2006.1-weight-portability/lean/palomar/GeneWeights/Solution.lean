import Mathlib

open scoped BigOperators Topology
namespace GeneWeightsChallenge

section Part0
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

end Part0

section Part1
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Explicit marginalization of the MSC topology and gene-error channel. -/
theorem observed_formula (r u : ℝ) (t j : Topology) :
    observedProb r u t j = factor r u t j / 3 := by
  fin_cases t <;> fin_cases j <;>
    simp [observedProb, mscProb, errorProb, factor, Fin.sum_univ_succ] <;> ring

theorem msc_probability_vector (u : ℝ) (hu : 0 ≤ u ∧ u ≤ 1) (t : Topology) :
    (∀ g, 0 ≤ mscProb u t g) ∧ ∑ g : Topology, mscProb u t g = 1 := by
  constructor
  · intro g
    unfold mscProb
    split_ifs <;> linarith [hu.1,hu.2]
  · fin_cases t <;> simp [mscProb, Fin.sum_univ_succ] <;> ring

theorem error_probability_vector (r : ℝ) (hr : 0 ≤ r ∧ r ≤ 1) (g : Topology) :
    (∀ j, 0 ≤ errorProb r g j) ∧ ∑ j : Topology, errorProb r g j = 1 := by
  constructor
  · intro j
    unfold errorProb
    split_ifs <;> linarith [hr.1,hr.2]
  · fin_cases g <;> simp [errorProb, Fin.sum_univ_succ] <;> ring

theorem positive_branch_realization (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) :
    ∃ d : ℝ, 0 < d ∧ u = 1-Real.exp (-d) := by
  refine ⟨-Real.log (1-u), ?_, ?_⟩
  · have h := Real.log_neg (by linarith : 0 < 1-u) (by linarith : 1-u < 1)
    linarith
  · rw [neg_neg, Real.exp_log (by linarith : 0 < 1-u)]
    ring

theorem base_pos (r u : ℝ) (hr : 0 ≤ r ∧ r ≤ 1)
    (hu0 : 0 < u) (hu1 : u < 1) : 0 < 1-u*r := by
  have h := mul_le_mul_of_nonneg_left hr.2 hu0.le
  linarith

theorem high_pos (r u : ℝ) (hr : 0 ≤ r ∧ r ≤ 1)
    (hu0 : 0 < u) : 0 < 1+2*u*r := by
  nlinarith [mul_nonneg hu0.le hr.1]

theorem factor_pos (r u : ℝ) (hr : 0 ≤ r ∧ r ≤ 1)
    (hu0 : 0 < u) (hu1 : u < 1) (t j : Topology) : 0 < factor r u t j := by
  unfold factor
  split_ifs
  · exact high_pos r u hr hu0
  · exact base_pos r u hr hu0 hu1

theorem logWeight_pos (r u : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hu0 : 0 < u) (hu1 : u < 1) : 0 < logWeight r u := by
  have hb := base_pos r u ⟨hr0.le,hr1⟩ hu0 hu1
  have hd : 1-u*r < 1+2*u*r := by nlinarith [mul_pos hu0 hr0]
  exact sub_pos.mpr (Real.log_lt_log hb hd)

@[simp] theorem logWeight_zero (u : ℝ) : logWeight 0 u = 0 := by simp [logWeight]

theorem logWeight_nonneg (r u : ℝ) (hr : 0 ≤ r ∧ r ≤ 1)
    (hu0 : 0 < u) (hu1 : u < 1) : 0 ≤ logWeight r u := by
  by_cases h : r=0
  · simp [h]
  · exact (logWeight_pos r u (lt_of_le_of_ne hr.1 (Ne.symm h)) hr.2 hu0 hu1).le

theorem normalizer_pos (n : Panel ι) : 0 < normalizer n := by
  apply Finset.prod_pos
  intro i _
  exact Finset.prod_pos (fun j _ => pow_pos (by norm_num) _)

theorem likelihood_evidence (r : ι → ℝ) (u : ℝ) (n : Panel ι) (t : Topology) :
    likelihood r u n t = evidence r u n t / normalizer n := by
  unfold likelihood evidence normalizer
  simp_rw [observed_formula, div_pow]
  simp only [Finset.prod_div_distrib]

theorem evidence_pos (r : ι → ℝ) (hr : Qualities r) (u : ℝ)
    (hu0 : 0 < u) (hu1 : u < 1) (n : Panel ι) (t : Topology) :
    0 < evidence r u n t := by
  apply Finset.prod_pos
  intro i _
  exact Finset.prod_pos (fun j _ => pow_pos (factor_pos _ _ (hr i) hu0 hu1 t j) _)

theorem log_factor (r u : ℝ) (t j : Topology) :
    Real.log (factor r u t j) = Real.log (1-u*r) +
      if j=t then logWeight r u else 0 := by
  by_cases h : j=t <;> simp [factor, h, logWeight] <;> ring

/-- The model's exact log likelihood, up to a topology-independent term. -/
theorem log_evidence (r : ι → ℝ) (hr : Qualities r) (u : ℝ)
    (hu0 : 0 < u) (hu1 : u < 1) (n : Panel ι) (t : Topology) :
    Real.log (evidence r u n t) = baseline r u n + score (fun i => logWeight (r i) u) n t := by
  unfold evidence
  rw [Real.log_prod (fun i _ => ne_of_gt (Finset.prod_pos
    (fun j _ => pow_pos (factor_pos _ _ (hr i) hu0 hu1 t j) _)))]
  have hrow (i : ι) :
      Real.log (∏ j : Topology, factor (r i) u t j ^ n i j) =
        (∑ j : Topology, (n i j : ℝ)*Real.log (1-u*r i)) +
          logWeight (r i) u * n i t := by
    rw [Real.log_prod (fun j _ => pow_ne_zero _
      (ne_of_gt (factor_pos _ _ (hr i) hu0 hu1 t j)))]
    simp_rw [Real.log_pow, log_factor, mul_add, mul_ite, mul_zero]
    rw [Finset.sum_add_distrib]
    simp [mul_comm]
  simp_rw [hrow]
  rw [Finset.sum_add_distrib]
  rfl

/-- Literal log likelihood, including the topology-independent factor 3 per locus. -/
theorem log_likelihood (r : ι → ℝ) (hr : Qualities r) (u : ℝ)
    (hu0 : 0 < u) (hu1 : u < 1) (n : Panel ι) (t : Topology) :
    Real.log (likelihood r u n t) =
      (baseline r u n - Real.log (normalizer n)) +
        score (fun i => logWeight (r i) u) n t := by
  rw [likelihood_evidence,
    Real.log_div (ne_of_gt (evidence_pos r hr u hu0 hu1 n t))
      (ne_of_gt (normalizer_pos n)),log_evidence r hr u hu0 hu1 n t]
  ring

theorem likelihood_order (r : ι → ℝ) (hr : Qualities r) (u : ℝ)
    (hu0 : 0 < u) (hu1 : u < 1) (n : Panel ι) (s t : Topology) :
    likelihood r u n s ≤ likelihood r u n t ↔
      score (fun i => logWeight (r i) u) n s ≤ score (fun i => logWeight (r i) u) n t := by
  rw [likelihood_evidence, likelihood_evidence,
    div_le_div_iff_of_pos_right (normalizer_pos n)]
  rw [← Real.log_le_log_iff (evidence_pos r hr u hu0 hu1 n s)
    (evidence_pos r hr u hu0 hu1 n t),
    log_evidence r hr u hu0 hu1 n s, log_evidence r hr u hu0 hu1 n t]
  exact add_le_add_iff_left _

theorem likelihood_winner (r : ι → ℝ) (hr : Qualities r) (u : ℝ)
    (hu0 : 0 < u) (hu1 : u < 1) (n : Panel ι) (t : Topology) :
    Winner (likelihood r u n) t ↔ Winner (score (fun i => logWeight (r i) u) n) t := by
  unfold Winner
  exact forall_congr' (fun s => likelihood_order r hr u hu0 hu1 n s t)

/-- A finite scalar expectation, not an asymptotic consistency assertion. -/
theorem expectedScore_formula (w r : ι → ℝ) (u : ℝ) (m : ι → ℕ)
    (t s : Topology) : expectedScore w r u m t s =
      ∑ i, (m i : ℝ)*w i*observedProb (r i) u t s := by
  simp [expectedScore, mul_ite, mul_comm, mul_left_comm, mul_assoc]

/-- Fixed positive weights preserve the true topology's population preference. -/
theorem population_score_gap (w r : ι → ℝ) (u : ℝ) (m : ι → ℕ)
    (t s : Topology) (hst : s ≠ t) :
    expectedScore w r u m t t - expectedScore w r u m t s =
      u * ∑ i, (m i : ℝ)*w i*r i := by
  rw [expectedScore_formula,expectedScore_formula,
    ← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [observed_formula,observed_formula]
  simp [factor,hst]
  ring

theorem population_score_gap_pos (w r : ι → ℝ) (u : ℝ) (m : ι → ℕ)
    (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, 0 ≤ r i) (hu : 0 < u)
    (hex : ∃ i, 0 < m i ∧ 0 < w i ∧ 0 < r i)
    (t s : Topology) (hst : s ≠ t) :
    expectedScore w r u m t s < expectedScore w r u m t t := by
  apply sub_pos.mp
  rw [population_score_gap w r u m t s hst]
  apply mul_pos hu
  apply Finset.sum_pos'
  · intro i _
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hw i)) (hr i)
  · obtain ⟨i,hm,hw,hr⟩ := hex
    exact ⟨i,Finset.mem_univ i,mul_pos (mul_pos (by exact_mod_cast hm) hw) hr⟩

end Part1

section Part2
open scoped Topology

/-- One derivative suffices; no approximation near the unresolved branch is used. -/
theorem logWeight_hasDerivAt (r u : ℝ) (hr : 0 ≤ r ∧ r ≤ 1)
    (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt (logWeight r)
      (3*r / ((1+2*u*r)*(1-u*r))) u := by
  have hhigh : HasDerivAt (fun x : ℝ => 1+2*x*r) (2*r) u := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      ((hasDerivAt_id u).mul_const (2*r)).const_add 1
  have hlow : HasDerivAt (fun x : ℝ => 1-x*r) (-r) u := by
    simpa using ((hasDerivAt_id u).mul_const r).const_sub 1
  have hd := (hhigh.log (ne_of_gt (high_pos r u hr hu0))).sub
    (hlow.log (ne_of_gt (base_pos r u hr hu0 hu1)))
  apply hd.congr_deriv
  field_simp [ne_of_gt (high_pos r u hr hu0), ne_of_gt (base_pos r u hr hu0 hu1)]
  <;> ring

/-- If two model weights stay proportional at all ILS levels, the reliabilities
are equal. Evaluating the derivative identity at three points proves rigidity. -/
theorem proportional_rigidity (a b k : ℝ)
    (ha0 : 0 < a) (ha1 : a ≤ 1) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (h : ∀ u : ℝ, 0 < u → u < 1 → logWeight a u = k*logWeight b u) :
    a=b ∧ k=1 := by
  have poly (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) :
      (a-k*b) + (a*b-k*a*b)*u + (2*k*a^2*b-2*a*b^2)*u^2 = 0 := by
    have he : logWeight a =ᶠ[𝓝 u] (fun x => k*logWeight b x) := by
      filter_upwards [Ioo_mem_nhds hu0 hu1] with x hx
      exact h x hx.1 hx.2
    have da := logWeight_hasDerivAt a u ⟨ha0.le,ha1⟩ hu0 hu1
    have db := (logWeight_hasDerivAt b u ⟨hb0.le,hb1⟩ hu0 hu1).const_mul k
    have hd := da.unique (db.congr_of_eventuallyEq he)
    field_simp [ne_of_gt (high_pos a u ⟨ha0.le,ha1⟩ hu0),
      ne_of_gt (base_pos a u ⟨ha0.le,ha1⟩ hu0 hu1),
      ne_of_gt (high_pos b u ⟨hb0.le,hb1⟩ hu0),
      ne_of_gt (base_pos b u ⟨hb0.le,hb1⟩ hu0 hu1)] at hd
    nlinarith [hd]
  have h1 := poly (1/4) (by norm_num) (by norm_num)
  have h2 := poly (1/2) (by norm_num) (by norm_num)
  have h3 := poly (3/4) (by norm_num) (by norm_num)
  have hc : a-k*b=0 := by nlinarith [h1,h2,h3]
  have hl : a*b-k*a*b=0 := by nlinarith [h1,h2,h3]
  have hk : k=1 := by
    apply mul_right_cancel₀ (mul_ne_zero (ne_of_gt ha0) (ne_of_gt hb0))
    nlinarith [hl]
  constructor
  · rw [hk] at hc
    linarith
  · exact hk

/-- All integer replication comparisons determine the relative weight exactly. -/
theorem ratios_from_integer_panels (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : ∀ m n : ℕ, (m : ℝ)*a ≤ n*b ↔ (m : ℝ)*c ≤ n*d) :
    a/b = c/d := by
  have no_lt (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b)
      (hc : 0 < c) (hd : 0 < d)
      (hh : ∀ m n : ℕ, (m : ℝ)*a ≤ n*b ↔ (m : ℝ)*c ≤ n*d) :
      ¬a/b < c/d := by
    intro hlt
    obtain ⟨q,hqa,hqc⟩ := exists_rat_btwn hlt
    have hq : (0 : ℚ) < q := by
      exact_mod_cast lt_trans (div_pos ha hb) hqa
    have hnum : 0 ≤ q.num := (Rat.num_pos.mpr hq).le
    have hn : (0 : ℝ) < q.den := by exact_mod_cast q.pos
    have hncast : ((q.num.toNat : ℕ) : ℝ) = (q.num : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg hnum)
    have hrep : (q : ℝ) = (q.num.toNat : ℝ) / q.den := by
      rw [Rat.cast_def, hncast]
    rw [hrep] at hqa hqc
    have hleft := (div_lt_div_iff₀ hb hn).1 hqa
    have hright := (div_lt_div_iff₀ hn hd).1 hqc
    have hm : (q.den : ℝ)*a ≤ q.num.toNat*b := by nlinarith [hleft]
    have hc' := (hh q.den q.num.toNat).1 hm
    nlinarith [hright]
  exact le_antisymm (le_of_not_gt (no_lt c d a b hc hd ha hb
    (fun m n => (h m n).symm))) (le_of_not_gt (no_lt a b c d ha hb hc hd h))

end Part2

section Part3
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

@[simp] theorem pair_score_zero (w : ι → ℝ) (i j : ι) (m n : ℕ) :
    score w (pairPanel i j m n) 0 = w i*m := by
  simp [score, pairPanel, mul_ite]

@[simp] theorem pair_score_one (w : ι → ℝ) (i j : ι) (m n : ℕ) :
    score w (pairPanel i j m n) 1 = w j*n := by
  simp [score, pairPanel, mul_ite]

@[simp] theorem pair_score_two (w : ι → ℝ) (i j : ι) (m n : ℕ) :
    score w (pairPanel i j m n) 2 = 0 := by
  simp [score, pairPanel]

theorem pair_winner_one (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (i j : ι) (m n : ℕ) :
    Winner (score w (pairPanel i j m n)) 1 ↔ (m : ℝ)*w i ≤ n*w j := by
  constructor
  · intro h
    have h0 := h 0
    simpa [mul_comm] using h0
  · intro h t
    fin_cases t
    · simpa [mul_comm] using h
    · exact le_refl _
    · simp only [pair_score_two, pair_score_one]
      exact mul_nonneg (hw j) (Nat.cast_nonneg n)

theorem single_winner_one (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (i : ι) :
    Winner (score w (pairPanel i i 1 0)) 1 ↔ w i=0 := by
  rw [pair_winner_one w hw]
  simp only [Nat.cast_one, Nat.cast_zero, one_mul, zero_mul]
  constructor
  · intro h; exact le_antisymm h (hw i)
  · intro h; simp [h]

/-- Portability forces every two-class replication comparison to be preserved. -/
theorem portable_integer_comparisons (w r : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hr : Qualities r) (hp : Portable w r) (u : ℝ)
    (hu0 : 0 < u) (hu1 : u < 1) (i j : ι) (m n : ℕ) :
    (m : ℝ)*w i ≤ n*w j ↔
      (m : ℝ)*logWeight (r i) u ≤ n*logWeight (r j) u := by
  rw [← pair_winner_one w hw i j m n,
    hp u hu0 hu1 (pairPanel i j m n) 1,
    likelihood_winner r hr u hu0 hu1 (pairPanel i j m n) 1,
    pair_winner_one _ (fun k => logWeight_nonneg (r k) u (hr k) hu0 hu1)]

/-- Even uninformative locus classes have their weight forced: exactly zero. -/
theorem portable_zero_pattern (w r : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hr : Qualities r) (hp : Portable w r) (i : ι) : r i=0 ↔ w i=0 := by
  have he := portable_integer_comparisons w r hw hr hp (1/2)
    (by norm_num) (by norm_num) i i 1 0
  simp only [Nat.cast_one, Nat.cast_zero, one_mul, zero_mul] at he
  constructor
  · intro h
    have hle : w i ≤ 0 := he.2 (by simp [h])
    exact le_antisymm hle (hw i)
  · intro h
    have hle : logWeight (r i) (1/2) ≤ 0 := he.1 (by simp [h])
    by_contra hn
    have hp' := logWeight_pos (r i) (1/2)
      (lt_of_le_of_ne (hr i).1 (Ne.symm hn)) (hr i).2 (by norm_num) (by norm_num)
    linarith

theorem portable_positive_pair (w r : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hr : Qualities r) (hp : Portable w r) (i j : ι)
    (hi : 0 < r i) (hj : 0 < r j) : r i=r j ∧ w i=w j := by
  have hwi : 0 < w i := lt_of_le_of_ne (hw i) (Ne.symm (by
    intro h
    exact (ne_of_gt hi) ((portable_zero_pattern w r hw hr hp i).2 h)))
  have hwj : 0 < w j := lt_of_le_of_ne (hw j) (Ne.symm (by
    intro h
    exact (ne_of_gt hj) ((portable_zero_pattern w r hw hr hp j).2 h)))
  have hprop : ∀ u : ℝ, 0 < u → u < 1 →
      logWeight (r i) u = (w i/w j)*logWeight (r j) u := by
    intro u hu0 hu1
    have hfi := logWeight_pos (r i) u hi (hr i).2 hu0 hu1
    have hfj := logWeight_pos (r j) u hj (hr j).2 hu0 hu1
    have he := ratios_from_integer_panels (w i) (w j)
      (logWeight (r i) u) (logWeight (r j) u) hwi hwj hfi hfj
      (portable_integer_comparisons w r hw hr hp u hu0 hu1 i j)
    field_simp [ne_of_gt hwj, ne_of_gt hfj] at he ⊢
    nlinarith [he]
  obtain ⟨hrij,hk⟩ := proportional_rigidity (r i) (r j) (w i/w j)
    hi (hr i).2 hj (hr j).2 hprop
  refine ⟨hrij, ?_⟩
  exact (div_eq_one_iff_eq (ne_of_gt hwj)).1 hk

theorem score_smul (w : ι → ℝ) (n : Panel ι) (c : ℝ) (t : Topology) :
    score (fun i => c*w i) n t = c*score w n t := by
  unfold score
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem winner_pos_scale (v : Topology → ℝ) (c : ℝ) (hc : 0 < c) (t : Topology) :
    Winner (fun j => c*v j) t ↔ Winner v t := by
  unfold Winner
  exact forall_congr' (fun j => mul_le_mul_left hc)

/-- Complete portability characterization, including an empty class set and
zero-reliability classes. Every finite repeated panel is quantified explicitly. -/
theorem portability_iff (w r : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hr : Qualities r) :
    Portable w r ↔ UniformInformative w r := by
  constructor
  · intro hp
    exact ⟨portable_zero_pattern w r hw hr hp,
      portable_positive_pair w r hw hr hp⟩
  · rintro ⟨hz,heq⟩ u hu0 hu1 n t
    rw [likelihood_winner r hr u hu0 hu1 n t]
    by_cases hex : ∃ i, 0 < r i
    · obtain ⟨i,hi⟩ := hex
      have hwi : 0 < w i := lt_of_le_of_ne (hw i) (Ne.symm (by
        intro h; exact (ne_of_gt hi) ((hz i).2 h)))
      let c := logWeight (r i) u / w i
      have hc : 0 < c := div_pos
        (logWeight_pos (r i) u hi (hr i).2 hu0 hu1) hwi
      have hfun : (fun j => logWeight (r j) u) = (fun j => c*w j) := by
        funext j
        by_cases hj : r j=0
        · simp [hj,(hz j).1 hj]
        · obtain ⟨hrji,hwji⟩ := heq j i
            (lt_of_le_of_ne (hr j).1 (Ne.symm hj)) hi
          rw [hrji,hwji]
          dsimp [c]
          field_simp [ne_of_gt hwi]
      rw [hfun]
      have hs : score (fun j => c*w j) n = fun j => c*score w n j := by
        funext j
        exact score_smul w n c j
      rw [hs,winner_pos_scale _ c hc]
    · have hrzero : ∀ i, r i=0 := by
        intro i
        apply le_antisymm _ (hr i).1
        exact le_of_not_gt (fun h => hex ⟨i,h⟩)
      have hwzero : ∀ i, w i=0 := fun i => (hz i).1 (hrzero i)
      simp [Winner,score,hrzero,hwzero]

end Part3

section Part4
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Three equally spaced roots force a quadratic to vanish identically. -/
theorem quadratic_three_points (A B C L d : ℝ) (hd : 0 < d)
    (h1 : A+B*(L+d)+C*(L+d)^2=0)
    (h2 : A+B*(L+2*d)+C*(L+2*d)^2=0)
    (h3 : A+B*(L+3*d)+C*(L+3*d)^2=0) : A=0 ∧ B=0 ∧ C=0 := by
  have hCprod : (2*d^2)*C=0 := by nlinarith [h1,h2,h3]
  have hC : C=0 := (mul_eq_zero.mp hCprod).resolve_left
    (ne_of_gt (mul_pos (by norm_num) (sq_pos_of_pos hd)))
  rw [hC] at h1 h2 h3
  have hBprod : d*B=0 := by nlinarith [h1,h2]
  have hB : B=0 := (mul_eq_zero.mp hBprod).resolve_left (ne_of_gt hd)
  exact ⟨by rw [hB] at h1; simpa using h1,hB,hC⟩

/-- Model-weight proportionality is rigid even on an arbitrarily short open interval. -/
theorem proportional_rigidity_on (a b k lo hi : ℝ)
    (ha0 : 0 < a) (ha1 : a ≤ 1) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hlo : 0 ≤ lo) (hhi : hi ≤ 1) (hspan : lo < hi)
    (h : ∀ u : ℝ, lo < u → u < hi → logWeight a u = k*logWeight b u) :
    a=b ∧ k=1 := by
  have poly (u : ℝ) (huL : lo < u) (huH : u < hi) :
      (a-k*b)+(a*b-k*a*b)*u+(2*k*a^2*b-2*a*b^2)*u^2=0 := by
    have hu0 : 0 < u := lt_of_le_of_lt hlo huL
    have hu1 : u < 1 := lt_of_lt_of_le huH hhi
    have he : logWeight a =ᶠ[𝓝 u] (fun x => k*logWeight b x) := by
      filter_upwards [Ioo_mem_nhds huL huH] with x hx
      exact h x hx.1 hx.2
    have da := logWeight_hasDerivAt a u ⟨ha0.le,ha1⟩ hu0 hu1
    have db := (logWeight_hasDerivAt b u ⟨hb0.le,hb1⟩ hu0 hu1).const_mul k
    have hd := da.unique (db.congr_of_eventuallyEq he)
    field_simp [ne_of_gt (high_pos a u ⟨ha0.le,ha1⟩ hu0),
      ne_of_gt (base_pos a u ⟨ha0.le,ha1⟩ hu0 hu1),
      ne_of_gt (high_pos b u ⟨hb0.le,hb1⟩ hu0),
      ne_of_gt (base_pos b u ⟨hb0.le,hb1⟩ hu0 hu1)] at hd
    nlinarith [hd]
  let d := (hi-lo)/4
  have hd : 0 < d := by dsimp [d]; linarith
  have h1 := poly (lo+d) (by linarith) (by dsimp [d]; linarith)
  have h2 := poly (lo+2*d) (by linarith) (by dsimp [d]; linarith)
  have h3 := poly (lo+3*d) (by linarith) (by dsimp [d]; linarith)
  obtain ⟨hc,hl,_⟩ := quadratic_three_points (a-k*b) (a*b-k*a*b)
    (2*k*a^2*b-2*a*b^2) lo d hd h1 h2 h3
  have hk : k=1 := by
    apply mul_right_cancel₀ (mul_ne_zero (ne_of_gt ha0) (ne_of_gt hb0))
    nlinarith [hl]
  exact ⟨by rw [hk] at hc; linarith,hk⟩

/-- Localized form of the all-panel criterion. The open interval can be arbitrarily small. -/
theorem portability_interval_iff (w r : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hr : Qualities r) (lo hi : ℝ) (hlo : 0 ≤ lo) (hhi : hi ≤ 1)
    (hspan : lo < hi) : PortableOn w r lo hi ↔ UniformInformative w r := by
  constructor
  · intro hp
    have cmp (u : ℝ) (huL : lo < u) (huH : u < hi) (i j : ι) (m n : ℕ) :
        (m : ℝ)*w i ≤ n*w j ↔
          (m : ℝ)*logWeight (r i) u ≤ n*logWeight (r j) u := by
      have hu0 := lt_of_le_of_lt hlo huL
      have hu1 := lt_of_lt_of_le huH hhi
      rw [← pair_winner_one w hw i j m n,
        hp u huL huH (pairPanel i j m n) 1,
        likelihood_winner r hr u hu0 hu1 (pairPanel i j m n) 1,
        pair_winner_one _ (fun k => logWeight_nonneg (r k) u (hr k) hu0 hu1)]
    let mid := (lo+hi)/2
    have hmL : lo < mid := by dsimp [mid]; linarith
    have hmH : mid < hi := by dsimp [mid]; linarith
    have hz : ∀ i, r i=0 ↔ w i=0 := by
      intro i
      have he := cmp mid hmL hmH i i 1 0
      simp only [Nat.cast_one,Nat.cast_zero,one_mul,zero_mul] at he
      constructor
      · intro h
        exact le_antisymm (he.2 (by simp [h])) (hw i)
      · intro h
        have hle := he.1 (show w i ≤ 0 by simp [h])
        by_contra hn
        have hh := logWeight_pos (r i) mid
          (lt_of_le_of_ne (hr i).1 (Ne.symm hn)) (hr i).2
          (lt_of_le_of_lt hlo hmL) (lt_of_lt_of_le hmH hhi)
        linarith
    refine ⟨hz,?_⟩
    intro i j hri hrj
    have hwi : 0 < w i := lt_of_le_of_ne (hw i) (Ne.symm (by
      intro h; exact (ne_of_gt hri) ((hz i).2 h)))
    have hwj : 0 < w j := lt_of_le_of_ne (hw j) (Ne.symm (by
      intro h; exact (ne_of_gt hrj) ((hz j).2 h)))
    have hpw : ∀ u : ℝ, lo < u → u < hi →
        logWeight (r i) u = (w i/w j)*logWeight (r j) u := by
      intro u huL huH
      have hu0 := lt_of_le_of_lt hlo huL
      have hu1 := lt_of_lt_of_le huH hhi
      have hfi := logWeight_pos (r i) u hri (hr i).2 hu0 hu1
      have hfj := logWeight_pos (r j) u hrj (hr j).2 hu0 hu1
      have he := ratios_from_integer_panels (w i) (w j)
        (logWeight (r i) u) (logWeight (r j) u) hwi hwj hfi hfj
        (cmp u huL huH i j)
      field_simp [ne_of_gt hwj,ne_of_gt hfj] at he ⊢
      nlinarith [he]
    obtain ⟨hrij,hk⟩ := proportional_rigidity_on (r i) (r j) (w i/w j) lo hi
      hri (hr i).2 hrj (hr j).2 hlo hhi hspan hpw
    exact ⟨hrij,(div_eq_one_iff_eq (ne_of_gt hwj)).1 hk⟩
  · intro hu u huL huH n t
    exact (portability_iff w r hw hr).2 hu u
      (lt_of_le_of_lt hlo huL) (lt_of_lt_of_le huH hhi) n t

/-- Distinct informative fidelities force an actual maximizing-set change on
some finite panel within every nonempty open ILS interval. -/
theorem interval_decision_change (r : ι → ℝ) (hr : Qualities r)
    (lo hi : ℝ) (hlo : 0 ≤ lo) (hhi : hi ≤ 1) (hspan : lo < hi)
    (i j : ι) (hri : 0 < r i) (hrj : 0 < r j) (hne : r i ≠ r j) :
    ∃ u v : ℝ, ∃ n : Panel ι, ∃ t : Topology,
      lo < u ∧ u < hi ∧ lo < v ∧ v < hi ∧
      ¬(Winner (likelihood r u n) t ↔ Winner (likelihood r v n) t) := by
  classical
  let mid := (lo+hi)/2
  have hmL : lo < mid := by dsimp [mid]; linarith
  have hmH : mid < hi := by dsimp [mid]; linarith
  have hm0 := lt_of_le_of_lt hlo hmL
  have hm1 := lt_of_lt_of_le hmH hhi
  let w := fun k => logWeight (r k) mid
  have hw : ∀ k, 0 ≤ w k := fun k => logWeight_nonneg (r k) mid (hr k) hm0 hm1
  by_contra hn
  have hp : PortableOn w r lo hi := by
    intro v hvL hvH n t
    have hbase : Winner (score w n) t ↔ Winner (likelihood r mid n) t :=
      (likelihood_winner r hr mid hm0 hm1 n t).symm
    apply hbase.trans
    by_contra he
    exact hn ⟨mid,v,n,t,hmL,hmH,hvL,hvH,he⟩
  have hsame := ((portability_interval_iff w r hw hr lo hi hlo hhi hspan).1 hp).2
    i j hri hrj
  exact hne hsame.1

end Part4

section Part5
/-- The three-locus probabilities are obtained from the actual latent channel. -/
theorem witness_low_likelihoods :
    likelihood witnessReliability (1/2) (witnessPanel 1) 0 = 28/675 ∧
    likelihood witnessReliability (1/2) (witnessPanel 1) 1 = 49/1080 ∧
    likelihood witnessReliability (1/2) (witnessPanel 1) 2 = 2/135 := by
  norm_num [likelihood,witnessReliability,witnessPanel,witnessCall,
    observed_formula,factor,Fin.prod_univ_succ]

theorem witness_high_likelihoods :
    likelihood witnessReliability (19/20) (witnessPanel 1) 0 = 93217/2700000 ∧
    likelihood witnessReliability (19/20) (witnessPanel 1) 1 = 2783/84375 ∧
    likelihood witnessReliability (19/20) (witnessPanel 1) 2 = 22103/5400000 := by
  norm_num [likelihood,witnessReliability,witnessPanel,witnessCall,
    observed_formula,factor,Fin.prod_univ_succ]

/-- Explicit strict reversal, with a third topology strictly worse in each model. -/
theorem three_gene_reversal :
    (∀ t : Topology, t ≠ 1 →
      likelihood witnessReliability (1/2) (witnessPanel 1) t <
        likelihood witnessReliability (1/2) (witnessPanel 1) 1) ∧
    (∀ t : Topology, t ≠ 0 →
      likelihood witnessReliability (19/20) (witnessPanel 1) t <
        likelihood witnessReliability (19/20) (witnessPanel 1) 0) := by
  obtain ⟨h0,h1,h2⟩ := witness_low_likelihoods
  obtain ⟨g0,g1,g2⟩ := witness_high_likelihoods
  constructor
  · intro t ht
    fin_cases t
    · rw [h0,h1]; norm_num
    · exact False.elim (ht rfl)
    · rw [h2,h1]; norm_num
  · intro t ht
    fin_cases t
    · exact False.elim (ht rfl)
    · rw [g1,g0]; norm_num
    · rw [g2,g0]; norm_num

/-- A single fixed score vector cannot agree with both actual likelihood decisions. -/
theorem witness_no_common_weights (w : Fin 3 → ℝ) :
    ¬((∀ t : Topology, Winner (score w (witnessPanel 1)) t ↔
        Winner (likelihood witnessReliability (1/2) (witnessPanel 1)) t) ∧
      (∀ t : Topology, Winner (score w (witnessPanel 1)) t ↔
        Winner (likelihood witnessReliability (19/20) (witnessPanel 1)) t)) := by
  rintro ⟨hl,hh⟩
  obtain ⟨hlo,hhi⟩ := three_gene_reversal
  have hw : Winner (score w (witnessPanel 1)) 1 := (hl 1).2 (by
    intro t
    by_cases ht : t=1
    · subst t; exact le_refl _
    · exact (hlo t ht).le)
  have hwrong := (hh 1).1 hw 0
  have hstrict := hhi 1 (by decide)
  linarith

/-- Exact branch-signal crossing polynomial for the three-gene panel. -/
theorem witness_difference (u : ℝ) :
    likelihood witnessReliability u (witnessPanel 1) 0 -
      likelihood witnessReliability u (witnessPanel 1) 1 =
        u*(24*u^2-16*u-5)/900 := by
  norm_num [likelihood,witnessReliability,witnessPanel,witnessCall,
    observed_formula,factor,Fin.prod_univ_succ]
  ring

/-- Ternary decisions need not move only once: the winner returns at higher signal. -/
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
  constructor
  · intro t ht
    fin_cases t <;> norm_num [likelihood,returningReliability,witnessPanel,
      witnessCall,observed_formula,factor,Fin.prod_univ_succ] at *
  · constructor
    · intro t ht
      fin_cases t <;> norm_num [likelihood,returningReliability,witnessPanel,
        witnessCall,observed_formula,factor,Fin.prod_univ_succ] at *
    · intro t ht
      fin_cases t <;> norm_num [likelihood,returningReliability,witnessPanel,
        witnessCall,observed_formula,factor,Fin.prod_univ_succ] at *

theorem returning_difference (u : ℝ) :
    likelihood returningReliability u (witnessPanel 1) 0 -
      likelihood returningReliability u (witnessPanel 1) 1 =
        u*(648*u^2-400*u+25)/22500 := by
  norm_num [likelihood,returningReliability,witnessPanel,witnessCall,
    observed_formula,factor,Fin.prod_univ_succ]
  ring

theorem witness_repeat (u : ℝ) (t : Topology) (k : ℕ) :
    likelihood witnessReliability u (witnessPanel k) t =
      likelihood witnessReliability u (witnessPanel 1) t ^ k := by
  fin_cases t <;>
    simp [likelihood,witnessPanel,witnessCall,Fin.prod_univ_succ,mul_pow]

theorem witness_low_posterior (k : ℕ) :
    posterior witnessReliability (1/2) (witnessPanel k) 1 =
      1/(1+(32/35 : ℝ)^k+(16/49 : ℝ)^k) := by
  obtain ⟨h0,h1,h2⟩ := witness_low_likelihoods
  unfold posterior
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,witness_repeat,h0,h1,h2]
  have ha : (28/675 : ℝ)^k = (32/35 : ℝ)^k*(49/1080 : ℝ)^k := by
    rw [← mul_pow]
    norm_num
  have hc : (2/135 : ℝ)^k = (16/49 : ℝ)^k*(49/1080 : ℝ)^k := by
    rw [← mul_pow]
    norm_num
  rw [ha,hc]
  have he : (32/35 : ℝ)^k*(49/1080 : ℝ)^k+
      ((49/1080 : ℝ)^k+(16/49 : ℝ)^k*(49/1080 : ℝ)^k) =
      (49/1080 : ℝ)^k*(1+(32/35 : ℝ)^k+(16/49 : ℝ)^k) := by ring
  rw [he]
  simpa using mul_div_mul_left (1 : ℝ)
    (1+(32/35 : ℝ)^k+(16/49 : ℝ)^k)
    (pow_ne_zero k (by norm_num : (49/1080 : ℝ) ≠ 0))

theorem witness_high_posterior (k : ℕ) :
    posterior witnessReliability (19/20) (witnessPanel k) 0 =
      1/(1+(89056/93217 : ℝ)^k+(22103/186434 : ℝ)^k) := by
  obtain ⟨h0,h1,h2⟩ := witness_high_likelihoods
  unfold posterior
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,witness_repeat,h0,h1,h2]
  have hb : (2783/84375 : ℝ)^k = (89056/93217 : ℝ)^k*(93217/2700000 : ℝ)^k := by
    rw [← mul_pow]
    norm_num
  have hc : (22103/5400000 : ℝ)^k = (22103/186434 : ℝ)^k*(93217/2700000 : ℝ)^k := by
    rw [← mul_pow]
    norm_num
  rw [hb,hc]
  have he : (93217/2700000 : ℝ)^k+
      ((89056/93217 : ℝ)^k*(93217/2700000 : ℝ)^k+
       (22103/186434 : ℝ)^k*(93217/2700000 : ℝ)^k) =
      (93217/2700000 : ℝ)^k*
        (1+(89056/93217 : ℝ)^k+(22103/186434 : ℝ)^k) := by ring
  rw [he]
  simpa using mul_div_mul_left (1 : ℝ)
    (1+(89056/93217 : ℝ)^k+(22103/186434 : ℝ)^k)
    (pow_ne_zero k (by norm_num : (93217/2700000 : ℝ) ≠ 0))

theorem reciprocal_error_bound (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : y ≤ x) :
    1-1/(1+x+y) ≤ 2*x := by
  have hd : 0 < 1+x+y := by linarith
  calc
    1-1/(1+x+y) = (x+y)/(1+x+y) := by field_simp [ne_of_gt hd]; ring
    _ ≤ x+y := (div_le_iff₀ hd).2 (by nlinarith [sq_nonneg (x+y)])
    _ ≤ 2*x := by linarith

/-- A fixed weight vector can disagree with an arbitrarily decisive model posterior.
This is a positive-probability profile construction, not a typical-data claim. -/
theorem witness_posterior_bounds (k : ℕ) :
    1-posterior witnessReliability (1/2) (witnessPanel k) 1 ≤ 2*(32/35 : ℝ)^k ∧
    1-posterior witnessReliability (19/20) (witnessPanel k) 0 ≤ 2*(89056/93217 : ℝ)^k := by
  rw [witness_low_posterior,witness_high_posterior]
  constructor
  · exact reciprocal_error_bound _ _ (pow_nonneg (by norm_num) _)
      (pow_nonneg (by norm_num) _) (pow_le_pow_left₀ (by norm_num) (by norm_num) k)
  · exact reciprocal_error_bound _ _ (pow_nonneg (by norm_num) _)
      (pow_nonneg (by norm_num) _) (pow_le_pow_left₀ (by norm_num) (by norm_num) k)

/-- Both opposite model conclusions can exceed any prescribed confidence below one. -/
theorem arbitrarily_decisive (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧
      1-ε < posterior witnessReliability (1/2) (witnessPanel k) 1 ∧
      1-ε < posterior witnessReliability (19/20) (witnessPanel k) 0 := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0 : ℝ) ≤ 89056/93217 by norm_num)
    (show (89056/93217 : ℝ) < 1 by norm_num)
  have he : ∀ᶠ k : ℕ in Filter.atTop, (89056/93217 : ℝ)^k < ε/2 :=
    ht.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε/2))
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 he
  let k := max N 1
  have hk : 0 < k := lt_of_lt_of_le (by norm_num : 0 < (1 : ℕ)) (le_max_right _ _)
  have hsmall := hN k (le_max_left _ _)
  have hlo : (32/35 : ℝ)^k ≤ (89056/93217 : ℝ)^k :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) k
  obtain ⟨hb,hc⟩ := witness_posterior_bounds k
  exact ⟨k,hk,by linarith,by linarith⟩

end Part5

end GeneWeightsChallenge
