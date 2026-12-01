module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic

/-! Finite independent locus laws, optimal local likelihoods and exact recovery. -/
@[expose] public section
namespace Discordance
open Finset Filter
open scoped Topology BigOperators
noncomputable section

/-- Retained splits distinguish a designated resolution exactly when every split has been seen,
    provided there is an alternative differing on each single split. For an unrooted binary
    tree the alternatives are nearest-neighbor interchanges. -/
theorem unique_iff_all_splits {A S : Type*} (trueTree : A) (present : A → S → Prop)
    (observed : S → Prop)
    (complete : ∀ t, (∀ s, present t s) → t = trueTree)
    (alternative : ∀ s, ∃ t, t ≠ trueTree ∧ ∀ z, z ≠ s → present t z) :
    (∀ t, (∀ s, observed s → present t s) → t = trueTree) ↔ ∀ s, observed s := by
  constructor
  · intro only s
    by_contra missed
    obtain ⟨t,ne,pres⟩ := alternative s
    exact ne (only t (fun z hz => pres z (fun eq => missed (eq ▸ hz))))
  · intro all t agree
    exact complete t (fun s => agree s (all s))

def bitWeight (q : ℝ) (x : Bool) : ℝ := if x then q else 1-q

def rowMass (m : Nat) (q : ℝ) (x : Fin m → Bool) : ℝ := ∏ j, bitWeight q (x j)

theorem row_total (m : Nat) (q : ℝ) : ∑ x, rowMass m q x = 1 := by
  simp only [rowMass, ← Fintype.prod_sum]
  simp [bitWeight]

def successMass (m : Nat) (q : ℝ) (x : Fin m → Bool) : ℝ :=
  if x = fun _ => false then 0 else rowMass m q x

theorem row_success (m : Nat) (q : ℝ) : ∑ x, successMass m q x = 1-(1-q)^m := by
  have eq (x : Fin m → Bool) : successMass m q x =
      rowMass m q x - (if x = fun _ => false then (1-q)^m else 0) := by
    by_cases h : x = fun _ => false <;> simp [successMass,h,rowMass,bitWeight]
  simp only [eq,sum_sub_distrib,row_total]
  simp

/-- The sum enumerates every independent report matrix with all true splits observed. -/
def collapseSuccess (k m : Nat) (q : ℝ) : ℝ :=
  ∑ x : Fin k → (Fin m → Bool), ∏ i, successMass m q (x i)

theorem collapse_exact (k m : Nat) (q : ℝ) :
    collapseSuccess k m q = (1-(1-q)^m)^k := by
  simp only [collapseSuccess,← Fintype.prod_sum,row_success]
  simp

theorem independent_window (err : Nat → ℝ) (lam : ℝ)
    (h : Tendsto (fun k : Nat => (k : ℝ)*err k) atTop (𝓝 lam)) :
    Tendsto (fun k : Nat => (1-err k)^k) atTop (𝓝 (Real.exp (-lam))) := by
  have arg : Tendsto (fun k : Nat => (k : ℝ)*(-err k)) atTop (𝓝 (-lam)) := by
    simpa only [mul_neg] using h.neg
  simpa only [sub_eq_add_neg] using Real.tendsto_one_add_pow_exp_of_tendsto arg

/-- If the single-block loss is asymptotic to C exp(-A), critical centering is
    A-log k. For discordant votes A includes the one-half log m prefactor. -/
theorem sharp_product_window (err A : Nat → ℝ) (C t : ℝ)
    (loss : Tendsto (fun k => err k * Real.exp (A k)) atTop (𝓝 C))
    (centered : Tendsto (fun k : Nat => A k - Real.log k) atTop (𝓝 t)) :
    Tendsto (fun k : Nat => (1-err k)^k) atTop (𝓝 (Real.exp (-(C*Real.exp (-t))))) := by
  apply independent_window
  apply (loss.mul ((Real.continuous_exp.tendsto _).comp centered.neg)).congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  change err k * Real.exp (A k) * Real.exp (-(A k - Real.log k)) = _
  rw [neg_sub,Real.exp_sub,Real.exp_log (by exact_mod_cast hk)]
  field_simp

theorem collapse_window (m : Nat → Nat) (q : ℝ) (lam : ℝ)
    (h : Tendsto (fun k : Nat => (k : ℝ)*(1-q)^(m k)) atTop (𝓝 lam)) :
    Tendsto (fun k => collapseSuccess k (m k) q) atTop (𝓝 (Real.exp (-lam))) := by
  simpa only [collapse_exact] using independent_window (fun k => (1-q)^(m k)) lam h

abbrev Vote := Option (Fin 3)

/-- The odds are a/b. The common factors are qb for a recorded topology and 1-q for a blank. -/
def singleWeight (base : Vote → ℝ) (odds : ℝ) (s : Fin 3) (z : Vote) :=
  base z * (if z = some s then odds else 1)

theorem likelihood_factor {m : Nat} (z : Fin m → Vote) (base : Vote → ℝ) (odds : ℝ) (s : Fin 3) :
    (∏ i, singleWeight base odds s (z i)) =
    (∏ i, base (z i)) * odds ^ (univ.filter (fun i => z i=some s)).card := by
  simp only [singleWeight,prod_mul_distrib]
  congr 1
  rw [← prod_filter]
  simp

theorem plurality_likelihood {m : Nat} (z : Fin m → Vote) (base : Vote → ℝ)
    (nonneg : ∀ v, 0 ≤ base v) (odds : ℝ) (bias : 1 ≤ odds) (win s : Fin 3)
    (wins : (univ.filter (fun i => z i=some s)).card ≤ (univ.filter (fun i => z i=some win)).card) :
    (∏ i, singleWeight base odds s (z i)) ≤ ∏ i, singleWeight base odds win (z i) := by
  rw [likelihood_factor,likelihood_factor]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ bias wins)
    (prod_nonneg (fun i _ => nonneg (z i)))

/-- Independent local likelihood maximizers jointly maximize the vector likelihood. -/
theorem joint_likelihood {I S : Type*} [Fintype I] (l : I → S → ℝ)
    (nonneg : ∀ i s, 0 ≤ l i s) (selected alternative : I → S)
    (localMax : ∀ i, l i (alternative i) ≤ l i (selected i)) :
    ∏ i, l i (alternative i) ≤ ∏ i, l i (selected i) :=
  Finset.prod_le_prod₀ (fun i _ => nonneg i _) (fun i _ => localMax i)

/-- For any randomized rule, averaging over its decision at a fixed report
    cannot exceed the likelihood of the best action. -/
theorem randomized_le_best {S : Type*} [Fintype S] (weight chance : S → ℝ) (best : S)
    (prob : ∀ s, 0 ≤ chance s) (total : ∑ s, chance s = 1)
    (optimal : ∀ s, weight s ≤ weight best) :
    (∑ s, chance s * weight s) ≤ weight best := by
  calc
    _ ≤ ∑ s, chance s * weight best :=
      sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (optimal s) (prob s))
    _ = _ := by rw [←sum_mul,total,one_mul]

/-- A constant-success Bayes rule is minimax under the uniform prior. -/
theorem worst_case_at_most {S : Type*} [Fintype S] [Nonempty S] (v : S → ℝ) (u : ℝ)
    (bound : (∑ s, v s) ≤ ∑ _s : S, u) : ∃ s, v s ≤ u := by
  by_contra! gt
  exact (not_lt_of_ge bound) (sum_lt_sum_of_nonempty (univ_nonempty) (fun s _ => gt s))

/-- This includes randomized tie-breaking by absorbing the probability of a correct
    decision into the nonnegative weight of each local report. -/
theorem independent_decisions {Ω : Type*} [Fintype Ω] (k : Nat) (correctWeight : Ω → ℝ) :
    (∑ z : Fin k → Ω, ∏ i, correctWeight (z i)) = (∑ v, correctWeight v)^k := by
  rw [← Fintype.prod_sum]
  simp

/-- A wrong pairwise likelihood comparison has mass at most the m-th power
    of the single-locus Bhattacharyya affinity. This includes ties. -/
theorem pairwise_error_bound {Ω : Type*} [Fintype Ω] (m : Nat) (p q : Ω → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) :
    (∑ z : Fin m → Ω, if (∏ i, p (z i)) ≤ (∏ i, q (z i)) then ∏ i, p (z i) else 0)
      ≤ (∑ x, Real.sqrt (p x * q x)) ^ m := by
  rw [← independent_decisions m (fun x => Real.sqrt (p x * q x))]
  apply sum_le_sum
  intro z _
  have pos : 0 ≤ ∏ i, Real.sqrt (p (z i)*q (z i)) := prod_nonneg (fun _ _ => Real.sqrt_nonneg _)
  split
  case isFalse => exact pos
  case isTrue le =>
    have sq : (∏ i, Real.sqrt (p (z i)*q (z i)))^2 = (∏ i, p (z i))*(∏ i, q (z i)) := by
      rw [←prod_pow,←prod_mul_distrib]
      exact prod_congr rfl (fun i _ => Real.sq_sqrt (mul_nonneg (hp _) (hq _)))
    have pp := prod_nonneg (s := (univ : Finset (Fin m))) (fun i _ => hp (z i))
    nlinarith [mul_le_mul_of_nonneg_left le pp]

/-- Normalizing constant after a symmetric exponential tilt of the pairwise vote difference. -/
theorem tilt_normalizer (q a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (norm : a+2*b=1) :
    (1-q) + q*b + 2*q*Real.sqrt a*Real.sqrt b =
      1-q*(Real.sqrt a-Real.sqrt b)^2 := by
  calc
    _ = 1-q*(a+b-2*Real.sqrt a*Real.sqrt b) := by linear_combination q*norm
    _ = _ := by rw [sub_sq,Real.sq_sqrt ha,Real.sq_sqrt hb]; ring

def channel (q a b : ℝ) (s : Fin 3) : Vote → ℝ
  | none => 1-q
  | some v => if v=s then q*a else q*b

theorem channel_total (q a b : ℝ) (norm : a+2*b=1) (s : Fin 3) :
    ∑ v, channel q a b s v = 1 := by
  fin_cases s <;> simp [Fintype.sum_option,Fin.sum_univ_succ,channel] <;> linear_combination q*norm

theorem channel_affinity (q a b : ℝ) (hq : 0 ≤ q) (qu : q ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (norm : a+2*b=1) :
    (∑ v, Real.sqrt (channel q a b 0 v * channel q a b 1 v)) =
      1-q*(Real.sqrt a-Real.sqrt b)^2 := by
  have c : Real.sqrt ((q*a)*(q*b)) = q*Real.sqrt a*Real.sqrt b := by
    rw [show q*a*(q*b)=q^2*(a*b) by ring,Real.sqrt_mul (sq_nonneg q),Real.sqrt_sq hq,Real.sqrt_mul ha]
    ring
  have d : Real.sqrt ((q*b)*(q*a)) = q*Real.sqrt a*Real.sqrt b := by rwa [mul_comm (q*b)]
  simp [Fintype.sum_option,Fin.sum_univ_succ,channel,c,d,Real.sqrt_mul_self (sub_nonneg.mpr qu),
    Real.sqrt_mul_self (mul_nonneg hq hb)]
  rw [←tilt_normalizer q a b ha hb norm]
  ring

theorem channel_pair_bound (m : Nat) (q a b : ℝ) (hq : 0 ≤ q) (qu : q ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (norm : a+2*b=1) :
    (∑ z : Fin m → Vote,
      if (∏ i, channel q a b 0 (z i)) ≤ (∏ i, channel q a b 1 (z i))
      then ∏ i, channel q a b 0 (z i) else 0) ≤ (1-q*(Real.sqrt a-Real.sqrt b)^2)^m := by
  have nn (s : Fin 3) (v : Vote) : 0 ≤ channel q a b s v := by
    cases v with
    | none => exact sub_nonneg.mpr qu
    | some v => simp only [channel]; split <;> positivity
  rw [←channel_affinity q a b hq qu ha hb norm]
  exact pairwise_error_bound m _ _ (nn 0) (nn 1)

/-- In a coupled finite experiment, every decoder's change in success probability
    is bounded by the mass of outcomes on which the coupled decisions differ. -/
theorem coupling_bound {Ω : Type*} [Fintype Ω] (mass : Ω → ℝ) (nonneg : ∀ x, 0 ≤ mass x)
    (actual ideal : Ω → Bool) :
    |(∑ x, if actual x then mass x else 0) - (∑ x, if ideal x then mass x else 0)| ≤
      ∑ x, if actual x ≠ ideal x then mass x else 0 := by
  rw [←sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro x _
  cases actual x <;> cases ideal x <;> simp [abs_of_nonneg (nonneg x)]

theorem uniform_transfer_window (actual ideal δ : Nat → ℝ) (u : ℝ)
    (bound : ∀ n, |actual n - ideal n| ≤ δ n)
    (small : Tendsto δ atTop (𝓝 0)) (window : Tendsto ideal atTop (𝓝 u)) :
    Tendsto actual atTop (𝓝 u) := by
  have zero : Tendsto (fun n => actual n - ideal n) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using small.neg) small
      (fun n => (abs_le.mp (bound n)).1) (fun n => (abs_le.mp (bound n)).2)
  simpa using zero.add window

end
end Discordance
