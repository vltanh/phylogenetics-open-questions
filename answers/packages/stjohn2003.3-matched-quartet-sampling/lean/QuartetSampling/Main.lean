module

public import QuartetSampling.Defs

@[expose] public section

open scoped BigOperators
open Filter

namespace QuartetSampling

/-- The JC69 state distribution sums to one along a pendant edge. -/
theorem jc_row_sum (length : ℝ) (x : State) : ∑ y : State, jc length x y = 1 := by
  fin_cases x <;> simp [jc,Fin.sum_univ_succ] <;> ring

/-- A JC69 edge preserves the uniform root distribution. -/
theorem jc_stationary (length : ℝ) (y : State) :
    ∑ x : State, (1 / 4 : ℝ) * jc length x y = 1 / 4 := by
  have hsym (x : State) : jc length x y = jc length y x := by
    by_cases h : x = y
    · subst y
      rfl
    · simp [jc,h,show y ≠ x from fun he => h he.symm]
  simp only [hsym,← Finset.mul_sum,jc_row_sum,mul_one]

/-- Suppressing an unobserved degree-two vertex adds its JC69 edge lengths. -/
theorem jc_compose (a b : ℝ) (x z : State) :
    ∑ y : State, jc a x y * jc b y z = jc (a+b) x z := by
  have h : Real.exp (-(4 / 3 : ℝ) * (a+b)) =
      Real.exp (-(4 / 3 : ℝ) * a) * Real.exp (-(4 / 3 : ℝ) * b) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold jc
  rw [h]
  fin_cases x <;> fin_cases z <;> simp [Fin.sum_univ_succ] <;> ring

/-- A shape-independent normalized alignment law gives success exactly one third. -/
theorem independent_shape_success {k : ℕ} (μ : Alignment k → ℝ) (hμ : ∑ A, μ A = 1)
    (rule : Rule k) (valid : IsRule rule) :
    (∑ q : Shape, ∑ A, μ A * rule A q) / 3 = 1 / 3 := by
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,valid.2,mul_one,hμ]

private theorem rising_step (s q : ℕ) :
    (s : ℝ) * (rising (s+1) q - rising s q) = (q : ℝ) * rising s q := by
  have left : rising s (q+1) = (s : ℝ) * rising (s+1) q := by
    unfold rising
    rw [Fin.prod_univ_succ]
    simp [Nat.add_comm, Nat.add_left_comm]
  have right : rising s (q+1) = ((s : ℝ) + q) * rising s q := by
    unfold rising
    rw [Fin.prod_univ_castSucc]
    push_cast
    simp [mul_comm]
  linarith [show (s : ℝ) * rising (s+1) q = ((s : ℝ) + q) * rising s q from left.symm.trans right]

private theorem totalMass_support_upper (r s : ℕ) (hs : r + 5 < s) : totalMass r s = 0 := by
  induction r generalizing s with
  | zero => simp [totalMass, show s ≠ 5 by omega]
  | succ r ih => simp [totalMass, ih s (by omega), ih (s-1) (by omega)]

private theorem totalMass_support_lower (r s : ℕ) (hs : s < 5) : totalMass r s = 0 := by
  induction r generalizing s with
  | zero => simp [totalMass, show s ≠ 5 by omega]
  | succ r ih => simp [totalMass, ih s hs, ih (s-1) (by omega)]

/-- Uniform mass on positive arm compositions is propagated by an increment. -/
theorem polya_uniform_step (m : Arm → ℕ) (positive : ∀ i, 0 < m i)
    (h : 5 < ∑ i, m i) :
    (∑ i, ((m i - 1 : ℕ) : ℝ) / (((∑ i, m i) - 1 : ℕ) : ℝ)) /
        ((((∑ i, m i) - 2).choose 4 : ℕ) : ℝ) =
      1 / ((((∑ i, m i) - 1).choose 4 : ℕ) : ℝ) := by
  let total := ∑ i, m i
  have hsum : ∑ i, ((m i - 1 : ℕ) : ℝ) = (total : ℝ) - 5 := by
    simp_rw [Nat.cast_pred (positive _), Finset.sum_sub_distrib, ← Nat.cast_sum]
    simp [total]
  have hstep : total - 2 + 1 = total - 1 := by dsimp [total]; omega
  have hstep' : total - 1 - 4 = total - 5 := by omega
  have hratio := Nat.choose_mul_succ_eq (total-2) 4
  rw [hstep,hstep'] at hratio
  have hreal := congrArg (fun k : ℕ => (k : ℝ)) hratio
  push_cast at hreal
  have h1 : 0 < ((((total - 1).choose 4) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have h2 : 0 < ((((total - 2).choose 4) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have h3 : 0 < ((total - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [← Finset.sum_div,hsum,div_div]
  change ((total : ℝ) - 5) /
    (((total - 1 : ℕ) : ℝ) * (((total - 2).choose 4 : ℕ) : ℝ)) =
    1 / (((total - 1).choose 4 : ℕ) : ℝ)
  apply (div_eq_div_iff (ne_of_gt (mul_pos h3 h2)) (ne_of_gt h1)).mpr
  have h5 : ((total - 5 : ℕ) : ℝ) = (total : ℝ) - 5 := by
    rw [Nat.cast_sub (show 5 ≤ total by omega)]
    norm_num
  rw [← h5, one_mul, mul_comm ((total - 1 : ℕ) : ℝ)]
  exact (mul_comm _ _).trans hreal.symm

/-- Inserting a leaf retains every arm label and appends a second copy of the split edge's arm. -/
theorem inserted_arm_count (es : List Edge) (e : ℕ) (old : Edge)
    (found : es[e]? = some old) (a : Arm) :
    ((insertLeaf es e).filter fun edge => edge.arm == some a).length =
      (es.filter fun edge => edge.arm == some a).length + if old.arm = some a then 1 else 0 := by
  obtain ⟨hi,he⟩ := List.getElem_of_getElem? found
  have mapset : (es.map Edge.arm).set e old.arm = es.map Edge.arm := by
    have hj : e < (es.map Edge.arm).length := by simpa using hi
    have h := List.set_getElem_self hj
    rw [List.getElem_map,he] at h
    exact h
  have maps : (insertLeaf es e).map Edge.arm = es.map Edge.arm ++ [old.arm,none] := by
    simp [insertLeaf,found,mapset]
  have lengths (edges : List Edge) :
      (edges.filter fun edge => edge.arm == some a).length =
      ((edges.map Edge.arm).filter fun arm => arm == some a).length := by
    rw [List.filter_map,List.length_map]
    rfl
  rw [lengths,lengths,maps,List.filter_append,List.length_append]
  by_cases h : old.arm = some a <;> simp [h]

/-- A newly attached, unobserved tip can be summed out at an edge subdivision. -/
theorem jc_prune_inserted_tip (a b pendant : ℝ) (x y : State) :
    ∑ u : State, ∑ z : State, jc a x u * jc b u y * jc pendant u z = jc (a+b) x y := by
  simp only [← Finset.mul_sum,jc_row_sum,mul_one,jc_compose]

/-- Products of bounded pendant perturbations have a quadratic remainder after linear terms. -/
theorem pendant_remainder (x : Fin 4 → ℝ) (r : ℝ) (hr : 0 ≤ r) (hle : r ≤ 1)
    (h : ∀ j, |x j| ≤ 3*r) :
    |(∏ j, (1+x j)) - 1 - ∑ j, x j| ≤ 243*r^2 := by
  let t := 3*r
  have ht : 0 ≤ t := by dsimp [t]; positivity
  let u := x 0 + x 1
  let v := u + x 2
  let E2 := x 0 * x 1
  let E3 := E2 + x 2 * u + x 2 * E2
  let E4 := E3 + x 3 * v + x 3 * E3
  have hu : |u| ≤ 2*t := by
    have hsum := (abs_add_le (x 0) (x 1)).trans (add_le_add (h 0) (h 1))
    dsimp [u,t]
    linarith
  have hv : |v| ≤ 3*t := by
    have hsum := (abs_add_le u (x 2)).trans (add_le_add hu (h 2))
    dsimp [v,t]
    linarith
  have h2 : |E2| ≤ t^2 := by
    have hh := mul_le_mul (h 0) (h 1) (abs_nonneg (x 1)) (show 0 ≤ 3*r by positivity)
    rw [← abs_mul] at hh
    change |E2| ≤ t*t at hh
    simpa only [pow_two] using hh
  have next {e z w E W : ℝ} (he : |e| ≤ E) (hz : |z| ≤ t)
      (hw : |w| ≤ W) : |e + z*w + z*e| ≤ E + t*W + t*E := by
    calc
      _ ≤ |e| + |z*w| + |z*e| :=
        (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ ≤ _ := by
        rw [abs_mul,abs_mul]
        exact add_le_add (add_le_add he (mul_le_mul hz hw (abs_nonneg _) ht))
          (mul_le_mul hz he (abs_nonneg _) ht)
  have h3 : |E3| ≤ 3*t^2 + t^3 := by
    have hh := next h2 (h 2) hu
    change |E3| ≤ _ at hh
    linarith only [hh, show t^2 + t*(2*t) + t*t^2 = 3*t^2+t^3 by ring]
  have h4 : |E4| ≤ 6*t^2 + 4*t^3 + t^4 := by
    have hh := next h3 (h 3) hv
    change |E4| ≤ _ at hh
    linarith only [hh, show (3*t^2+t^3) + t*(3*t) + t*(3*t^2+t^3) =
      6*t^2 + 4*t^3 + t^4 by ring]
  have hprod : (∏ j, (1+x j)) - 1 - ∑ j, x j = E4 := by
    simp [Fin.prod_univ_succ,Fin.sum_univ_succ,E4,E3,E2,u,v]
    ring
  rw [hprod]
  apply h4.trans
  have hcube : r^3 ≤ r^2 := calc
    r^3 = r^2*r := by ring
    _ ≤ r^2*1 := mul_le_mul_of_nonneg_left hle (sq_nonneg r)
    _ = _ := mul_one _
  have hfour : r^4 ≤ r^2 := calc
    r^4 = r^3*r := by ring
    _ ≤ r^2*1 := mul_le_mul hcube hle hr (sq_nonneg r)
    _ = _ := mul_one _
  dsimp [t]
  linarith only [hcube,hfour,show 6*(3*r)^2 + 4*(3*r)^3 + (3*r)^4 =
    54*r^2+108*r^3+81*r^4 by ring]

/-- Theorem 1: the induced arm counts are uniform conditional on their total. -/
def uniformArmCompositionsStatement {r : ℕ} (shape : Shape) (m : Arm → ℕ)
    (_positive : ∀ i, 0 < m i) : Prop :=
    countMass (r := r) shape m =
      totalMass r (∑ i, m i) / (((∑ i, m i) - 1).choose 4 : ℝ)

/-- Theorem 1: summing lengths and retaining the focal tips preserves the site law. -/
def stationaryJcRestrictionStatement {r : ℕ} (shape : Shape) (h : History r)
    (length : EdgeId r → ℝ) (_nonneg : ∀ e, 0 ≤ length e) (p : Pattern) : Prop :=
    fullMarginal shape h length p = quartetMass shape (inducedLengths shape h length) p

/-- Theorem 2: exact rising factorial moments before passage to the limit. -/
theorem total_rising_moments (r q : ℕ) :
    (∑ s : Fin (2 * r + 6), totalMass r s.val * rising s.val q) =
      rising 5 q * ∏ i : Fin r, (1 + (q : ℝ) / (2 * i.val + 5 : ℕ)) := by
  rw [Fin.sum_univ_eq_sum_range (fun s => totalMass r s * rising s q)]
  induction r with
  | zero =>
    have hh : (∑ s ∈ Finset.range (2 * 0 + 6), totalMass 0 s * rising s q) =
        totalMass 0 5 * rising 5 q := by
      apply Finset.sum_eq_single 5
      · intro b _ hb
        simp [totalMass,hb]
      · intro h
        exact False.elim (h (by decide))
    rw [hh]
    simp [totalMass]
  | succ r ih =>
    let d : ℝ := (2 * r + 5 : ℕ)
    let N := 2 * r + 6
    let a := fun s => totalMass r s * (1 - (s : ℝ) / d) * rising s q
    let b := fun s => totalMass r s * ((s : ℝ) / d) * rising (s+1) q
    have hd : 0 < d := by dsimp [d]; positivity
    have hN : 2 * (r + 1) + 6 = N + 2 := by dsimp [N]; omega
    have ha : ∑ s ∈ Finset.range (N+2), a s = ∑ s ∈ Finset.range N, a s := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      simp [a, totalMass_support_upper r N (by dsimp [N]; omega),
        totalMass_support_upper r (N+1) (by dsimp [N]; omega)]
    have hb : ∑ s ∈ Finset.range (N+1), b s = ∑ s ∈ Finset.range N, b s := by
      rw [Finset.sum_range_succ]
      simp [b,totalMass_support_upper r N (by dsimp [N]; omega)]
    have shift :
        ∑ s ∈ Finset.range (N+2),
          totalMass r (s-1) * (((s-1 : ℕ) : ℝ) / d) * rising s q =
        ∑ s ∈ Finset.range (N+1), b s := by
      rw [Finset.sum_range_succ']
      simp [b]
    have balance (s : ℕ) : a s + b s = totalMass r s * rising s q * (1 + (q : ℝ) / d) := by
      dsimp [a,b]
      field_simp
      have hh := rising_step s q
      linear_combination totalMass r s * hh
    rw [hN]
    simp only [totalMass,add_mul]
    change (∑ s ∈ Finset.range (N+2), (a s +
      totalMass r (s-1) * (((s-1 : ℕ) : ℝ) / d) * rising s q)) = _
    rw [Finset.sum_add_distrib,ha,shift,hb,← Finset.sum_add_distrib]
    simp_rw [balance,← Finset.sum_mul]
    change (∑ s ∈ Finset.range (2*r+6), totalMass r s * rising s q) *
      (1 + (q : ℝ) / d) = _
    rw [ih, Fin.prod_univ_castSucc, mul_assoc]
    rfl

/-- The total-count recurrence has unit mass at every insertion depth. -/
theorem total_probability_mass (r : ℕ) :
    ∑ s : Fin (2*r+6), totalMass r s.val = 1 := by
  simpa [rising] using total_rising_moments r 0

/-- The four-point rule returns a legal distribution even when it uses its fallback. -/
theorem four_point_is_rule (k : ℕ) : IsRule (fourPoint (k := k)) := by
  classical
  constructor
  · intro A q
    unfold fourPoint
    split <;> norm_num
  · intro A
    simp [fourPoint]

/-- Theorem 2: convergence of the normalized total to the chi-six CDF. -/
def totalChiSixStatement (x : ℝ) : Prop :=
    Tendsto (fun r => totalCDF r x) atTop (nhds (chiSixCDF x))

/-- Theorem 2: joint total CDF and simplex survival probabilities factor in the limit. -/
def jointCountLimitStatement (shape : Shape) (x : ℝ) (bounds : Arm → ℝ)
    (_nonneg : ∀ j, 0 ≤ bounds j) : Prop :=
    Tendsto (fun r => jointCountProbability r shape x bounds) atTop
      (nhds (chiSixCDF x * (max 0 (1 - ∑ j, bounds j))^4))

/-- Theorem 2: finite-law path length sums concentrate around their conditional means. -/
def inducedLengthConcentrationStatement {m : ℕ} (law : EdgeLaw m) (shape : Shape)
    (epsilon : ℝ) (_positive : 0 < epsilon) : Prop :=
    Tendsto (fun r => lengthDeviation r law shape epsilon) atTop (nhds 0)

/-- Theorem 3: chance performance at subexponential lengths for finite input length laws. -/
def subexponentialChanceStatement {m : ℕ} (law : EdgeLaw m) (a b : ℝ)
    (_ha : 0 < a) (_hab : a ≤ b) (_bounds : Bounded law a b)
    (k : ℕ → ℕ) (_positive : ∀ r, 0 < k r)
    (rules : ∀ r, Rule (k r)) (_valid : ∀ r, IsRule (rules r))
    (_small : Tendsto (fun r => Real.log (k r : ℝ) / sqrtTaxa r) atTop (nhds 0)) : Prop :=
    Tendsto (fun r => averageSuccess (r := r) law (rules r)) atTop
      (nhds (1 / 3 : ℝ))

/-- Theorem 3: exponential lower and four-point upper thresholds for a fixed target. -/
def exponentialSiteThresholdStatement {m : ℕ} (law : EdgeLaw m) (a b p : ℝ)
    (_ha : 0 < a) (_hab : a ≤ b) (_bounds : Bounded law a b)
    (_hp : 1 / 3 < p) (_hp' : p < 1) : Prop :=
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ r in atTop,
      (∀ k : ℕ, 0 < k → (k : ℝ) ≤ Real.exp (c * sqrtTaxa r) →
        ∀ rule : Rule k, IsRule rule → averageSuccess (r := r) law rule < p) ∧
      (∀ k : ℕ, Real.exp (C * sqrtTaxa r) ≤ (k : ℝ) →
        p ≤ averageSuccess (r := r) law (fourPoint (k := k)))

end QuartetSampling
