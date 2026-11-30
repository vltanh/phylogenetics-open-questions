import RareRoute.Routing
import RareRoute.Testing
import RareRoute.Distances

namespace RareRoute.Quartet
open Finset
noncomputable section

def baseline (e : ℝ) : ℝ := 1/6-e/12
def gap (e : ℝ) : ℝ := e/2
def common (e : ℝ) : ℝ := 2/3-e/3
def p (e : ℝ) : Fin 3 → ℝ := ![common e, baseline e+gap e, baseline e]
def q (e : ℝ) : Fin 3 → ℝ := ![common e, baseline e, baseline e+gap e]

def treeCF (u : ℝ) (split j : Fin 3) : ℝ := if j = split then 1-2*u/3 else u/3

/-- Standard MSC quartet kernel applied to the split and internal length
read from the actual metric tree. The unit length is log 2. -/
def metricCF (t : MTree) (j : Fin 3) : ℝ :=
  let s := MTree.fourSums t
  if s.1 < s.2.1 ∧ s.1 < s.2.2 then
    treeCF ((1/2:ℝ)^((s.2.1-s.1)/2)) 0 j
  else if s.2.1 < s.1 ∧ s.2.1 < s.2.2 then
    treeCF ((1/2:ℝ)^((s.1-s.2.1)/2)) 1 j
  else
    treeCF ((1/2:ℝ)^((s.1-s.2.2)/2)) 2 j

/-- The three route classes are A, C, and the S_i exits. -/
def routeCF (second : Bool) (k : ℕ) (source : Fin (k+2)) (j : Fin 3) : ℝ :=
  if source = 0 then treeCF (1/2) (if second then 2 else 1) j
  else if source = 1 then treeCF (1/4) 0 j
  else treeCF (1/2) 0 j

def routedCF (second : Bool) (k : ℕ) (j : Fin 3) : ℝ :=
  ∑ i, sourceMass (k+1) i * routeCF second k i j

theorem metricCF_route (second : Bool) (k : ℕ) (source : Fin (k+2)) (j : Fin 3) :
    metricCF (MTree.emittedRaw second k source.val) j = routeCF second k source j := by
  by_cases h0 : source = 0
  · subst source
    cases second
    · simp only [metricCF, MTree.fourSums_rareA, routeCF, ↓reduceIte]
      have h10 : ¬k+10 < k+8 := by omega
      have h8 : k+8 < k+10 := by omega
      have hd : (k+10-(k+8))/2=1 := by omega
      simp [h10,h8,hd]
    · simp only [metricCF, MTree.fourSums_rareB, routeCF, ↓reduceIte]
      have h10 : ¬k+10 < k+8 := by omega
      have hd : (k+10-(k+8))/2=1 := by omega
      simp [h10,hd]
  · by_cases h1 : source = 1
    · subst source
      simp only [metricCF, MTree.fourSums_C, routeCF, ↓reduceIte]
      have h7 : k+7 < k+11 := by omega
      have hd : (k+11-(k+7))/2=2 := by omega
      norm_num [h7,hd]
    · have hs : 2 ≤ source.val := by
        have hv0 : source.val ≠ 0 := fun h => h0 (Fin.ext h)
        have hv1 : source.val ≠ 1 := fun h => h1 (Fin.ext h)
        omega
      have hu : source.val ≤ k+1 := by omega
      simp only [metricCF, MTree.fourSums_side second k source.val hs hu, routeCF,h0,h1,↓reduceIte]
      have h9 : k+9 < k+11 := by omega
      have hd : (k+11-(k+9))/2=1 := by omega
      simp [h9,hd]

theorem routedCF_from_metric_tree (second : Bool) (k : ℕ) (j : Fin 3) :
    (∑ i : Fin (k+2), sourceMass (k+1) i *
      metricCF (MTree.emittedRaw second k i.val) j) = routedCF second k j := by
  simp only [metricCF_route,routedCF]

theorem source_one (k : ℕ) : sourceMass (k+1) (1 : Fin (k+2)) = epsilon (k+1) := by
  simp [sourceMass,sourceWeight,epsilon]

theorem routed_formula (second : Bool) (k : ℕ) (j : Fin 3) :
    routedCF second k j =
      (1-2*epsilon (k+1))*treeCF (1/2) 0 j +
      epsilon (k+1)*treeCF (1/4) 0 j +
      epsilon (k+1)*treeCF (1/2) (if second then 2 else 1) j := by
  let a := treeCF (1/2) 0 j
  let b := treeCF (1/4) 0 j
  let c := treeCF (1/2) (if second then 2 else 1) j
  have point (i : Fin (k+2)) : sourceMass (k+1) i * routeCF second k i j =
      sourceMass (k+1) i * a +
      (if i = 0 then epsilon (k+1)*(c-a) else 0) +
      (if i = 1 then epsilon (k+1)*(b-a) else 0) := by
    by_cases h0 : i = 0
    · subst i
      simp [routeCF,sourceMass_zero,a,b,c]
      ring
    · by_cases h1 : i = 1
      · subst i
        simp [routeCF,source_one,a,b,c]
        ring
      · simp [routeCF,h0,h1]
  unfold routedCF
  simp only [point,sum_add_distrib]
  rw [← sum_mul,sourceMass_total]
  simp only [sum_ite_eq',mem_univ,↓reduceIte]
  dsimp [a,b,c]
  ring

theorem routed_left (k : ℕ) : routedCF false k = p (epsilon (k+1)) := by
  funext j
  rw [routed_formula]
  fin_cases j <;> norm_num [treeCF,p,common,baseline,gap] <;> ring

theorem routed_right (k : ℕ) : routedCF true k = q (epsilon (k+1)) := by
  funext j
  rw [routed_formula]
  fin_cases j <;> norm_num [treeCF,q,common,baseline,gap] <;> ring

theorem p_total (e : ℝ) : ∑ i, p e i = 1 := by
  simp [p,common,baseline,gap,Fin.sum_univ_three]
  ring

theorem q_total (e : ℝ) : ∑ i, q e i = 1 := by
  simp [q,common,baseline,gap,Fin.sum_univ_three]
  ring

theorem p_nonneg {e : ℝ} (he : 0 ≤ e) (heh : e ≤ 1/2) (i : Fin 3) : 0 ≤ p e i := by
  fin_cases i <;> simp [p,common,baseline,gap] <;> linarith

theorem q_nonneg {e : ℝ} (he : 0 ≤ e) (heh : e ≤ 1/2) (i : Fin 3) : 0 ≤ q e i := by
  fin_cases i <;> simp [q,common,baseline,gap] <;> linarith

theorem p_coordinate_lower {e : ℝ} (he : 0 ≤ e) (heh : e ≤ 1/2) (i : Fin 3) :
    1/8 ≤ p e i := by
  fin_cases i <;> simp [p,common,baseline,gap] <;> linarith

theorem q_coordinate_lower {e : ℝ} (he : 0 ≤ e) (heh : e ≤ 1/2) (i : Fin 3) :
    1/8 ≤ q e i := by
  fin_cases i <;> simp [q,common,baseline,gap] <;> linarith

theorem laws_distinct {e : ℝ} (he : 0 < e) : p e ≠ q e := by
  intro h
  have hi := congrFun h (1 : Fin 3)
  norm_num [p,q,baseline,gap,common] at hi
  linarith

def affinity {Ω : Type*} [Fintype Ω] (P Q : Ω → ℝ) : ℝ :=
  ∑ i, Real.sqrt (P i)*Real.sqrt (Q i)

def overlap {Ω : Type*} [Fintype Ω] (P Q : Ω → ℝ) : ℝ := ∑ i, min (P i) (Q i)

def optimalRisk {Ω : Type*} [Fintype Ω] (P Q : Ω → ℝ) : ℝ := overlap P Q / 2

def risk {Ω : Type*} [Fintype Ω] (P Q test : Ω → ℝ) : ℝ :=
  (∑ i, P i*(1-test i)+Q i*test i)/2

def likelihoodTest {Ω : Type*} (P Q : Ω → ℝ) (i : Ω) : ℝ :=
  if Q i ≤ P i then 1 else 0

theorem optimal_le_risk {Ω : Type*} [Fintype Ω] (P Q test : Ω → ℝ)
    (range : ∀ i, 0 ≤ test i ∧ test i ≤ 1) : optimalRisk P Q ≤ risk P Q test := by
  apply (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<2)).2
  apply sum_le_sum
  intro i _
  by_cases h : P i ≤ Q i
  · rw [min_eq_left h]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (range i).1]
  · rw [min_eq_right (le_of_not_ge h)]
    nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (sub_nonneg.mpr (range i).2)]

theorem likelihood_exact {Ω : Type*} [Fintype Ω] (P Q : Ω → ℝ) :
    risk P Q (likelihoodTest P Q) = optimalRisk P Q := by
  unfold risk optimalRisk overlap
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases h : Q i ≤ P i
  · simp [likelihoodTest,h,min_eq_right h]
  · simp [likelihoodTest,h,min_eq_left (le_of_not_ge h)]

theorem overlap_le_affinity {Ω : Type*} [Fintype Ω] (P Q : Ω → ℝ)
    (hp : ∀ i, 0 ≤ P i) (hq : ∀ i, 0 ≤ Q i) : overlap P Q ≤ affinity P Q := by
  apply sum_le_sum
  intro i _
  by_cases h : P i ≤ Q i
  · rw [min_eq_left h]
    have hs := Real.sqrt_le_sqrt h
    nlinarith [Real.sq_sqrt (hp i),
      mul_nonneg (Real.sqrt_nonneg (P i)) (sub_nonneg.mpr hs)]
  · rw [min_eq_right (le_of_not_ge h)]
    have hs := Real.sqrt_le_sqrt (le_of_not_ge h)
    nlinarith [Real.sq_sqrt (hq i),
      mul_nonneg (Real.sqrt_nonneg (Q i)) (sub_nonneg.mpr hs)]

theorem affinity_sq_le_twice_overlap {Ω : Type*} [Fintype Ω] (P Q : Ω → ℝ)
    (hp : ∀ i, 0 ≤ P i) (hq : ∀ i, 0 ≤ Q i)
    (np : ∑ i, P i = 1) (nq : ∑ i, Q i = 1) :
    affinity P Q ^ 2 ≤ 2*overlap P Q := by
  let lo := fun i => min (P i) (Q i)
  let hi := fun i => max (P i) (Q i)
  have hlo : ∀ i, 0 ≤ lo i := fun i => le_min (hp i) (hq i)
  have hhi : ∀ i, 0 ≤ hi i := fun i => (hp i).trans (le_max_left _ _)
  have hsplit : (∑ i, lo i)+(∑ i, hi i)=2 := by
    rw [← sum_add_distrib]
    simp only [lo,hi,min_add_max]
    rw [sum_add_distrib,np,nq]
    norm_num
  have heq : affinity P Q = ∑ i, Real.sqrt (lo i)*Real.sqrt (hi i) := by
    apply sum_congr rfl
    intro i _
    by_cases h : P i ≤ Q i
    · simp [lo,hi,min_eq_left h,max_eq_right h]
    · simp [lo,hi,min_eq_right (le_of_not_ge h),max_eq_left (le_of_not_ge h),mul_comm]
  have hcs := Real.sum_sqrt_mul_sqrt_le univ hlo hhi
  have slo : 0 ≤ ∑ i, lo i := sum_nonneg (fun i _ => hlo i)
  have shi : 0 ≤ ∑ i, hi i := sum_nonneg (fun i _ => hhi i)
  have sa : 0 ≤ affinity P Q := sum_nonneg (fun _ _ => by positivity)
  rw [← heq] at hcs
  have sqbound := (sq_le_sq₀ sa (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).2 hcs
  rw [mul_pow,Real.sq_sqrt slo,Real.sq_sqrt shi] at sqbound
  change affinity P Q^2 ≤ 2*(∑ i, lo i)
  nlinarith [sq_nonneg (∑ i, lo i)]

theorem product_affinity {Ω : Type*} [Fintype Ω] (P Q : Ω → ℝ) (m : ℕ)
    (hp : ∀ i, 0 ≤ P i) (hq : ∀ i, 0 ≤ Q i) :
    affinity (fun w : Fin m → Ω => productMass P w)
      (fun w : Fin m → Ω => productMass Q w) = affinity P Q ^ m := by
  rw [← productMass_total (fun i => Real.sqrt (P i)*Real.sqrt (Q i)) m]
  apply sum_congr rfl
  intro w _
  unfold productMass
  rw [Real.sqrt_prod _ (fun i _ => hp _),Real.sqrt_prod _ (fun i _ => hq _),prod_mul_distrib]

def rho (e : ℝ) : ℝ :=
  common e + 2*Real.sqrt (baseline e)*Real.sqrt (baseline e+gap e)

theorem rho_eq {e : ℝ} (he : 0 ≤ e) (heh : e ≤ 1/2) :
    affinity (p e) (q e) = rho e := by
  have hc : 0 ≤ common e := by unfold common; linarith
  simp [affinity,p,q,rho,Fin.sum_univ_three]
  nlinarith [Real.sq_sqrt hc]

theorem rho_bounds {e : ℝ} (he : 0 ≤ e) (heh : e ≤ 1/2) :
    1-e^2/2 ≤ rho e ∧ rho e ≤ 1-e^2/6 := by
  let b := baseline e
  let d := gap e
  let u := Real.sqrt (b+d)
  let v := Real.sqrt b
  have hb : 1/8 ≤ b := by dsimp [b,baseline]; linarith
  have hbd : b+d ≤ 3/8 := by dsimp [b,d,baseline,gap]; linarith
  have hd : 0 ≤ d := by dsimp [d,gap]; positivity
  have b0 : 0 ≤ b := by linarith
  have bd0 : 0 ≤ b+d := add_nonneg b0 hd
  have hu : u^2=b+d := Real.sq_sqrt bd0
  have hv : v^2=b := Real.sq_sqrt b0
  have u0 : 0 ≤ u := Real.sqrt_nonneg _
  have v0 : 0 ≤ v := Real.sqrt_nonneg _
  have vu : v ≤ u := Real.sqrt_le_sqrt (by linarith)
  have norm : common e+2*b+d=1 := by dsimp [b,d,common,baseline,gap]; ring
  have loss : 1-rho e=(u-v)^2 := by
    dsimp [rho]
    change 1-(common e+2*v*u)=(u-v)^2
    nlinarith
  have product : (u-v)^2*(u+v)^2=d^2 := by
    calc (u-v)^2*(u+v)^2=(u^2-v^2)^2 := by ring
         _ = d^2 := by rw [hu,hv]; ring
  have hslo : 1/2 ≤ (u+v)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr vu) (by linarith : 0 ≤ u+3*v)]
  have hshi : (u+v)^2 ≤ 3/2 := by
    nlinarith [sq_nonneg (u-v)]
  have hlo := mul_nonneg (sq_nonneg (u-v)) (sub_nonneg.mpr hslo)
  have hhi := mul_nonneg (sq_nonneg (u-v)) (sub_nonneg.mpr hshi)
  have deq : d=e/2 := rfl
  rw [deq] at product
  constructor <;> nlinarith

theorem rho_nonneg {e : ℝ} (he : 0 ≤ e) (heh : e ≤ 1/2) : 0 ≤ rho e := by
  have h := (rho_bounds he heh).1
  nlinarith [mul_nonneg he (sub_nonneg.mpr heh)]

def sampleRisk (e : ℝ) (m : ℕ) : ℝ :=
  optimalRisk (fun w : Fin m → Fin 3 => productMass (p e) w)
    (fun w : Fin m → Fin 3 => productMass (q e) w)

theorem sample_bounds {e : ℝ} (he : 0 ≤ e) (heh : e ≤ 1/2) (m : ℕ) :
    (rho e^m)^2/4 ≤ sampleRisk e m ∧ sampleRisk e m ≤ rho e^m/2 := by
  have hp := p_nonneg he heh
  have hq := q_nonneg he heh
  have hwp (w : Fin m → Fin 3) : 0 ≤ productMass (p e) w :=
    prod_nonneg (fun i _ => hp _)
  have hwq (w : Fin m → Fin 3) : 0 ≤ productMass (q e) w :=
    prod_nonneg (fun i _ => hq _)
  have np : (∑ w : Fin m → Fin 3, productMass (p e) w)=1 := by
    rw [productMass_total,p_total,one_pow]
  have nq : (∑ w : Fin m → Fin 3, productMass (q e) w)=1 := by
    rw [productMass_total,q_total,one_pow]
  have lo := affinity_sq_le_twice_overlap _ _ hwp hwq np nq
  have hi := overlap_le_affinity _ _ hwp hwq
  rw [product_affinity _ _ m hp hq,rho_eq he heh] at lo hi
  unfold sampleRisk optimalRisk
  constructor <;> linarith

theorem sample_bounds_explicit {e : ℝ} (he : 0 ≤ e) (heh : e ≤ 1/2) (m : ℕ) :
    (1-(m:ℝ)*e^2)/4 ≤ sampleRisk e m ∧
      sampleRisk e m ≤ (1-e^2/6)^m/2 := by
  have hb := sample_bounds he heh m
  have hr := rho_bounds he heh
  have hr0 := rho_nonneg he heh
  have hx : 0 ≤ e^2/2 := by positivity
  have hx1 : e^2/2 ≤ 1 := by nlinarith [mul_nonneg he (sub_nonneg.mpr heh)]
  have hlowpow := pow_le_pow_left₀ (sub_nonneg.mpr hx1) hr.1 (2*m)
  have hber := RareRoute.bernoulli_lower (e^2/2) hx hx1 (2*m)
  have hpower : rho e^(2*m)=(rho e^m)^2 := by rw [mul_comm 2 m,pow_mul]
  rw [hpower] at hlowpow
  have hhighpow := pow_le_pow_left₀ hr0 hr.2 m
  constructor
  · push_cast at hber
    nlinarith
  · linarith

/-- At error at most 1/8, even the optimal fixed-quartet test needs a number
of loci of order 4^r. The bound concerns this quartet experiment only. -/
theorem quartet_loci_lower (k m : ℕ)
    (accuracy : sampleRisk (epsilon (k+1)) m ≤ 1/8) :
    (2:ℝ)^(2*k+1) ≤ m := by
  have he := (epsilon_pos (k+1)).le
  have heh := epsilon_le_half (k+1) (by omega)
  have hb := (sample_bounds_explicit he heh m).1
  have hmul : 1/2 ≤ (m:ℝ)*epsilon (k+1)^2 := by linarith
  have hp : 0 < (2:ℝ)^(2*(k+1)) := by positivity
  have heq : epsilon (k+1)^2=1/(2:ℝ)^(2*(k+1)) := by
    rw [epsilon,div_pow,one_pow,←pow_mul]
    congr 2
    omega
  rw [heq] at hmul
  have hm := (le_div_iff₀ hp).1 (show 1/2 ≤ (m:ℝ)/(2:ℝ)^(2*(k+1)) by
    simpa [div_eq_mul_inv] using hmul)
  rw [show 2*(k+1)=(2*k+1)+1 by omega,pow_succ] at hm
  nlinarith

theorem sample_upper_exp {e : ℝ} (he : 0 ≤ e) (heh : e ≤ 1/2) (m : ℕ) :
    sampleRisk e m ≤ Real.exp (-(m:ℝ)*e^2/6)/2 := by
  have h := (sample_bounds_explicit he heh m).2
  have hb : 0 ≤ 1-e^2/6 := by
    nlinarith [mul_nonneg he (sub_nonneg.mpr heh)]
  have heq : 1-e^2/6 ≤ Real.exp (-e^2/6) := by
    have hx := Real.add_one_le_exp (-e^2/6)
    linarith
  have hp := pow_le_pow_left₀ hb heq m
  rw [←Real.exp_nat_mul] at hp
  have hexp : Real.exp ((m:ℝ)*(-e^2/6)) = Real.exp (-(m:ℝ)*e^2/6) := by
    congr 1
    ring
  rw [hexp] at hp
  linarith

theorem sufficient_loci {e δ : ℝ} (he : 0 < e) (heh : e ≤ 1/2)
    (hd : 0 < δ) (m : ℕ)
    (hm : Real.log (1/(2*δ))/(e^2/6) ≤ m) : sampleRisk e m ≤ δ := by
  have hden : 0 < e^2/6 := by positivity
  have hlog := (div_le_iff₀ hden).1 hm
  have hneg : -(m:ℝ)*e^2/6 ≤ -Real.log (1/(2*δ)) := by nlinarith
  have hx := Real.exp_le_exp.mpr hneg
  rw [Real.exp_neg,Real.exp_log (by positivity : 0 < 1/(2*δ))] at hx
  have hinv : (1/(2*δ))⁻¹ = 2*δ := by field_simp
  rw [hinv] at hx
  have h := sample_upper_exp he.le heh m
  linarith

theorem ladder_sufficient_loci {δ : ℝ} (hd : 0 < δ) (k m : ℕ)
    (hm : 6*(4:ℝ)^(k+1)*Real.log (1/(2*δ)) ≤ m) :
    sampleRisk (epsilon (k+1)) m ≤ δ := by
  apply sufficient_loci (epsilon_pos (k+1))
    (epsilon_le_half (k+1) (by omega)) hd m
  have hfour : ((2:ℝ)^(k+1))^2=(4:ℝ)^(k+1) := by
    rw [←pow_mul, Nat.mul_comm (k+1) 2, pow_mul]
    norm_num
  have hrewrite : Real.log (1/(2*δ))/(epsilon (k+1)^2/6) =
      6*(4:ℝ)^(k+1)*Real.log (1/(2*δ)) := by
    calc Real.log (1/(2*δ))/(epsilon (k+1)^2/6) =
        6*((2:ℝ)^(k+1))^2*Real.log (1/(2*δ)) := by
          unfold epsilon
          field_simp
          ring
         _ = _ := by rw [hfour]
  rw [hrewrite]
  exact hm

end
end RareRoute.Quartet
