import PDARate
import RateBounds

namespace SackinProbabilities
open Finset Filter Topology Real

theorem conv_step (f : ℕ→ℚ) (t : ℕ) : (t+1:ℚ)*convolution f f (t+1) =
    ∑ p∈antidiagonal t, (((p.1+1:ℚ)*f (p.1+1))*f p.2 + f p.1*((p.2+1:ℚ)*f (p.2+1))) := by
  unfold convolution
  rw [mul_sum]
  trans ∑ p∈antidiagonal (t+1), ((p.1:ℚ)*f p.1*f p.2+f p.1*((p.2:ℚ)*f p.2))
  · apply sum_congr rfl
    intro p hp
    have eq : (p.1:ℚ)+p.2=t+1 := by exact_mod_cast mem_antidiagonal.mp hp
    rw [←eq]; ring
  · rw [sum_add_distrib]
    rw [Finset.Nat.sum_antidiagonal_succ (f := fun p=>(p.1:ℚ)*f p.1*f p.2),
      Finset.Nat.sum_antidiagonal_succ' (f := fun p=>f p.1*((p.2:ℚ)*f p.2))]
    simp [sum_add_distrib]

-- A universal lower factor obtained by the product of ancestor ratios.
private def ratioBound : ℕ→ℚ
  | 0 => 1
  | k+1 => ratioBound k*((2:ℚ)^(k+1)-1)/(2:ℚ)^(k+1)

private theorem ratio_pos (k : ℕ) : 0<ratioBound k := by
  induction k with
  | zero => decide
  | succ k ih => rw [ratioBound]; exact div_pos (mul_pos ih (sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega)))) (by positivity)

theorem ratio_quarter (k : ℕ) : (1/4:ℚ)≤ratioBound k := by
  have tail (j : ℕ) : (1/4:ℚ)+1/(2:ℚ)^(j+2) ≤ ratioBound (j+1) := by
    induction j with
    | zero => norm_num [ratioBound]
    | succ j ih =>
      let d := (2:ℚ)^(j+2)
      have hp : 4≤d := by
        dsimp [d]; rw [pow_add]; norm_num; linarith [one_le_pow₀ (a:=(2:ℚ)) (n:=j) (by norm_num)]
      have dp : 0<d := by linarith
      rw [ratioBound,le_div_iff₀ (by positivity)]
      calc
        _ ≤ ((1/4:ℚ)+1/d)*(d-1) := by
          rw [show j+1+2=(j+2)+1 by omega,pow_succ (2:ℚ) (j+2)]
          change (1/4+1/(d*2))*d ≤ _
          have l : 1/d≤(1/4:ℚ) := (div_le_div_iff₀ dp (by norm_num)).mpr (by linarith)
          calc
            _ = d/4+1/2 := by field_simp; ring
            _ ≤ d/4+3/4-1/d := by linarith
            _ = _ := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right ih (by linarith)
  cases k with
  | zero => norm_num [ratioBound]
  | succ k => exact le_trans (by linarith [show 0≤(1:ℚ)/2^(k+2) by positivity]) (tail k)

/-- Adjacent event probabilities, with the binomial multiplicity removed,
change by a bounded factor independently of height. -/
theorem adjacent_bounds (k t : ℕ) :
    ratioBound k*((2:ℚ)^k-t)*Z k t ≤ (t+1:ℚ)*Z k (t+1) ∧
    (t+1:ℚ)*Z k (t+1) ≤ ((2:ℚ)^k-t)*Z k t := by
  induction k generalizing t with
  | zero =>
    cases t with
    | zero => norm_num [Z,ratioBound]
    | succ t => cases t with
      | zero => norm_num [Z,ratioBound]
      | succ t => simp [Z]
  | succ k ih =>
    let q := (2:ℚ)^k
    let C := convolution (Z k) (Z k)
    have cin (a b : ℕ) : (a:ℚ)+b=t →
        ratioBound k*(2*q-t)*(Z k a*Z k b)≤
          ((a+1:ℚ)*Z k (a+1))*Z k b + Z k a*((b+1:ℚ)*Z k (b+1)) ∧
        ((a+1:ℚ)*Z k (a+1))*Z k b + Z k a*((b+1:ℚ)*Z k (b+1)) ≤
          (2*q-t)*(Z k a*Z k b) := by
      intro eq
      have a₁ := mul_le_mul_of_nonneg_right (ih a).1 (Z_nonneg k b)
      have a₂ := mul_le_mul_of_nonneg_right (ih a).2 (Z_nonneg k b)
      have b₁ := mul_le_mul_of_nonneg_left (ih b).1 (Z_nonneg k a)
      have b₂ := mul_le_mul_of_nonneg_left (ih b).2 (Z_nonneg k a)
      dsimp [q]; rw [←eq]; constructor <;> linarith
    have conv : ratioBound k*(2*q-t)*C t≤(t+1:ℚ)*C (t+1) ∧
        (t+1:ℚ)*C (t+1)≤(2*q-t)*C t := by
      change ratioBound k*(2*q-t)*convolution _ _ t≤_*convolution _ _ (t+1) ∧ _*convolution _ _ (t+1)≤_*convolution _ _ t
      rw [conv_step]
      unfold convolution
      rw [mul_sum,mul_sum]
      exact ⟨sum_le_sum fun p hp=>(cin _ _ (by exact_mod_cast mem_antidiagonal.mp hp)).1,
        sum_le_sum fun p hp=>(cin _ _ (by exact_mod_cast mem_antidiagonal.mp hp)).2⟩
    have qpos : 1≤q := one_le_pow₀ (by norm_num)
    have tp : 0≤(t:ℚ) := by positivity
    have den : 0<2*q+t-1 := by linarith
    have dpos : 0<2*q+t := by linarith
    have nn : 0≤C t := sum_nonneg fun _ _=>mul_nonneg (Z_nonneg ..) (Z_nonneg ..)
    by_cases valid : t≤2^(k+1)
    · have room : 0≤2*q-t := by
        have cap : (t:ℚ)≤2^(k+1) := by exact_mod_cast valid
        dsimp [q]; rw [pow_succ] at cap; linarith
      have eq₁ : Z (k+1) t = C t/(2*q+t-1) := by rw [Z,pow_succ]; dsimp [C,q,convolution];ring
      have eq₂ : Z (k+1) (t+1)=C (t+1)/(2*q+t) := by rw [Z,pow_succ]; push_cast; dsimp [C,q,convolution]; ring
      rw [eq₁,eq₂,ratioBound,pow_succ,←show 2*q=q*2 by ring]
      constructor
      · have rat : (2*q-1)*(2*q+t) ≤ (2*q)*(2*q+t-1) := by nlinarith
        have mul := mul_le_mul_of_nonneg_left rat (mul_nonneg (mul_nonneg (ratio_pos k).le room) nn)
        have qp : 0<2*q := by linarith
        calc
          _ = (ratioBound k*(2*q-t)*C t*(2*q-1))/(2*q*(2*q+t-1)) := by field_simp; ring
          _ ≤ (ratioBound k*(2*q-t)*C t)/(2*q+t) := by
            apply (div_le_div_iff₀ (mul_pos qp den) dpos).mpr
            linarith only [mul]
          _ ≤ ((t+1:ℚ)*C (t+1))/(2*q+t) := div_le_div_of_nonneg_right conv.1 dpos.le
          _ = _ := by ring
      · calc
          _ = ((t+1:ℚ)*C (t+1))/(2*q+t) := by ring
          _ ≤ ((2*q-t)*C t)/(2*q+t) := div_le_div_of_nonneg_right conv.2 dpos.le
          _ ≤ ((2*q-t)*C t)/(2*q+t-1) := div_le_div_of_nonneg_left (mul_nonneg room nn) den (by linarith)
          _ = _ := by ring
    · have out := Z_outside (k:=k+1) (t:=t) (by omega)
      have out' := Z_outside (k:=k+1) (t:=t+1) (by omega)
      rw [out,out']; simp


private theorem atom_pos (z : Plane) : 0<yule z := by
  induction z with
  | nil => decide
  | node _ l r a b => exact div_pos (mul_pos a b) (by positivity)

theorem Z_pos {k t : ℕ} (h:t≤2^k) : 0<Z k t := by
  rw [←yule_layer]
  apply sum_pos (fun z _=>atom_pos z)
  apply card_pos.mp
  rw [layer_card]
  exact Nat.choose_pos h

theorem Z_le_one (k t : ℕ) : Z k t≤1 := by
  rw [←yule_layer,←yule_normalized (2^k+t-1)]
  apply sum_le_sum_of_subset_of_nonneg _ (fun z _ _=>(atom_pos z).le)
  intro z h
  apply Tree.mem_treesOfNumNodesEq.mpr
  have e := ((mem_layer _ _ _).mp h).2; omega

/-- Average probability of an individual minimizing plane tree at a given budget. -/
def averageAtom (k t : ℕ) : ℚ := Z k t / (2^k).choose t

private theorem average_pos {k t : ℕ} (h:t≤2^k) : 0<averageAtom k t :=
  div_pos (Z_pos h) (by exact_mod_cast Nat.choose_pos h)

theorem adjacent_average {k t : ℕ} (h:t<2^k) :
    averageAtom k t≤4*averageAtom k (t+1) ∧ averageAtom k (t+1)≤averageAtom k t := by
  let q := 2^k
  have a : (0:ℚ)<q.choose t := by exact_mod_cast Nat.choose_pos h.le
  have b : (0:ℚ)<q.choose (t+1) := by exact_mod_cast Nat.choose_pos h
  have fact : (q.choose (t+1):ℚ)*(t+1)=(q.choose t:ℚ)*(q-t) := by
    have v : (q.choose (t+1):ℚ)*(t+1)=(q.choose t:ℚ)*((q-t:ℕ):ℚ) := by exact_mod_cast Nat.choose_succ_right_eq q t
    rwa [Nat.cast_sub h.le] at v
  have qeq : (q:ℚ)=2^k := by simp [q]
  have room : 0≤(q:ℚ)-t := sub_nonneg.mpr (by exact_mod_cast h.le)
  have low := (adjacent_bounds k t).1
  have high := (adjacent_bounds k t).2
  rw [←qeq] at low high
  have old := mul_le_mul_of_nonneg_right (ratio_quarter k) (mul_nonneg room (Z_nonneg k t))
  have low' : ((q:ℚ)-t)*Z k t≤4*((t+1:ℚ)*Z k (t+1)) := by linarith
  have small := mul_le_mul_of_nonneg_left low' a.le
  have large := mul_le_mul_of_nonneg_left high a.le
  unfold averageAtom
  change Z k t/(q.choose t:ℚ)≤4*(Z k (t+1)/(q.choose (t+1):ℚ)) ∧ _≤_
  have fac : (0:ℚ)<t+1 := by positivity
  constructor
  · rw [←mul_div_assoc,div_le_div_iff₀ a b]
    apply (mul_le_mul_right fac).mp
    linear_combination small + Z k t * fact
  · apply (div_le_div_iff₀ b a).mpr
    apply (mul_le_mul_right fac).mp
    linear_combination large - Z k t * fact

private theorem log_adj {k t : ℕ} (h:t<2^k) :
    |Real.log (averageAtom k (t+1):ℝ)-Real.log (averageAtom k t:ℝ)|≤Real.log 4 := by
  have a : (0:ℝ)<(averageAtom k t:ℝ) := by exact_mod_cast average_pos h.le
  have b : (0:ℝ)<(averageAtom k (t+1):ℝ) := by exact_mod_cast average_pos h
  have l : (averageAtom k t:ℝ)≤4*(averageAtom k (t+1):ℝ) := by exact_mod_cast (adjacent_average h).1
  have u : (averageAtom k (t+1):ℝ)≤(averageAtom k t:ℝ) := by exact_mod_cast (adjacent_average h).2
  have lg := Real.log_le_log a l
  rw [Real.log_mul (by norm_num) b.ne'] at lg
  rw [abs_le]
  constructor <;> linarith [Real.log_le_log b u,show (0:ℝ)≤Real.log 4 by positivity]

theorem log_average_lipschitz {k s t : ℕ} (hs:s≤2^k) (ht:t≤2^k) :
    |Real.log (averageAtom k s:ℝ)-Real.log (averageAtom k t:ℝ)|≤|(s:ℝ)-t| * Real.log 4 := by
  wlog h:s≤t generalizing s t
  · simpa only [abs_sub_comm] using this ht hs (by omega)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  have rec (d : ℕ) (h : s+d≤2^k) :
      |Real.log (averageAtom k s:ℝ)-Real.log (averageAtom k (s+d):ℝ)| ≤ d*Real.log 4 := by
    induction d with
    | zero => simp
    | succ d ih =>
      have hp := h
      have inc := log_adj (k:=k) (t:=s+d) (by omega)
      rw [abs_sub_comm] at inc
      rw [←Nat.add_assoc]; push_cast
      exact le_trans (abs_sub_le _ (Real.log (averageAtom k (s+d):ℝ)) _) (by linarith [ih (by omega)])
  have eq : (s:ℝ)-(s+d:ℕ)=-(d:ℝ) := by push_cast;ring
  rw [eq,abs_neg,abs_of_nonneg (by positivity : 0≤(d:ℝ))]
  exact rec d ht


private theorem doubled_lower (k t : ℕ) (h:t≤2^k) :
    Z k t^2/(4*(2:ℚ)^k)≤Z (k+1) (t+t) := by
  have tp : (t:ℚ)≤2^k := by exact_mod_cast h
  have q : 1≤(2:ℚ)^k := one_le_pow₀ (by norm_num)
  have den : 0<(2:ℚ)^(k+1)+(t+t)-1 := by rw [pow_succ]; linarith [show 0≤(t:ℚ) by positivity]
  rw [Z]
  push_cast
  have l : Z k t*Z k t≤∑ p ∈ antidiagonal (t+t),Z k p.1*Z k p.2 :=
    single_le_sum (fun i _=>mul_nonneg (Z_nonneg ..) (Z_nonneg ..)) (show (t,t)∈antidiagonal (t+t) by simp)
  rw [pow_two]
  calc
    _ ≤ (Z k t*Z k t)/((2:ℚ)^(k+1)+(t+t)-1) := by
      apply div_le_div_of_nonneg_left (mul_nonneg (Z_nonneg ..) (Z_nonneg ..)) den
      rw [pow_succ]; linarith
    _ ≤ _ := div_le_div_of_nonneg_right l den.le

private theorem near_double_lower {k t s : ℕ} (h:t≤2^k) (hs:s≤2^(k+1)) (step:s=t+t ∨ s=t+t+1) :
    Z k t^2/(32*((2:ℚ)^k)^2)≤Z (k+1) s := by
  have base := doubled_lower k t h
  have q : 1≤(2:ℚ)^k := one_le_pow₀ (by norm_num)
  rcases step with rfl|rfl
  · exact le_trans (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith [sq_nonneg ((2:ℚ)^k-1)])) base
  · have stepq := (adjacent_bounds (k+1) (t+t)).1
    have out : (1:ℚ)≤2^(k+1)-(t+t:ℕ) := by
      have a : ((t+t:ℕ):ℚ)+1≤2^(k+1) := by exact_mod_cast hs
      linarith
    have lo := mul_le_mul (ratio_quarter (k+1)) out (by norm_num : (0:ℚ)≤1) (ratio_pos _).le
    have p0 := Z_nonneg (k+1) (t+t)
    have p1 := Z_nonneg (k+1) (t+t+1)
    have extra : ((t+t:ℕ):ℚ)+1≤2*(2:ℚ)^k := by
      have v : ((t+t:ℕ):ℚ)+1≤(2:ℚ)^(k+1) := by exact_mod_cast hs
      rw [pow_succ] at v; linarith
    have a := mul_le_mul_of_nonneg_right lo p0
    have b := mul_le_mul_of_nonneg_right extra p1
    have c : Z (k+1) (t+t)≤8*(2:ℚ)^k*Z (k+1) (t+t+1) := by linarith
    apply (div_le_iff₀ (by positivity)).mpr
    have base' := (div_le_iff₀ (by positivity)).mp base
    have larger := mul_le_mul_of_nonneg_right c (by positivity : 0≤4*(2:ℚ)^k)
    linarith only [base',larger]

noncomputable def slotLog (k t : ℕ) := Real.log (Z k t:ℝ)/(2:ℝ)^k

private noncomputable def loss (k : ℕ) := (2*(k:ℝ)+5)*Real.log 2/(2:ℝ)^(k+1)

private theorem loss_summable : Summable loss := by
  have geom : Summable (fun r : ℕ=>(1/2:ℝ)^r) := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have rg : Summable (fun r : ℕ=>(r:ℝ)*(1/2:ℝ)^r) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (r:=(1/2:ℝ)) (by norm_num)
  refine ((rg.mul_right (Real.log 2)).add (geom.mul_right (5*Real.log 2/2))).congr fun k=>?_
  unfold loss
  rw [pow_succ,div_pow,one_pow];ring

private theorem rate_step {k t s : ℕ} (h:t≤2^k) (hs:s≤2^(k+1)) (step:s=t+t ∨ s=t+t+1) :
    slotLog k t-loss k≤slotLog (k+1) s := by
  have c : (Z k t:ℝ)^2/(32*((2:ℝ)^k)^2)≤(Z (k+1) s:ℝ) := by exact_mod_cast near_double_lower h hs step
  have tp : (0:ℝ)<(Z k t:ℝ) := by exact_mod_cast Z_pos h
  have l := Real.log_le_log (by positivity) c
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow] at l
  have eq : Real.log 32=5*Real.log 2 := by convert Real.log_pow (2:ℝ) 5 using 1;norm_num
  rw [eq] at l
  unfold slotLog loss
  calc
    _ = (2*Real.log (Z k t:ℝ) - (2*(k:ℝ)+5)*Real.log 2)/(2:ℝ)^(k+1) := by
      rw [pow_succ];field_simp;ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      push_cast at l
      linarith

private theorem bounded_almost_mono {a e : ℕ→ℝ} (ub : ∀ i,a i≤0) (pos : ∀ i,0≤e i)
    (error : Summable e) (step : ∀ i,a i-e i≤a (i+1)) : ∃ l,Tendsto a atTop (𝓝 l) := by
  let sum := fun n=> ∑ i∈range n,e i
  have mono : Monotone (fun n=>a n+sum n) := by
    apply monotone_nat_of_le_succ
    intro n
    simp only [sum,sum_range_succ]
    linarith [step n]
  have bound : BddAbove (Set.range (fun n=>a n+sum n)) := by
    refine ⟨∑' n,e n,?_⟩
    rintro x ⟨n,rfl⟩
    have le := error.sum_le_tsum (range n) (fun i _=>pos i)
    dsimp [sum]; linarith [ub n]
  have monoLimit := tendsto_atTop_ciSup mono bound
  refine ⟨(⨆ n,a n+sum n)-(∑' n,e n),?_⟩
  simpa [sum] using monoLimit.sub error.hasSum.tendsto_sum_nat

/-- Every path of nested dyadic budget intervals has a limiting log mass. -/
theorem binary_budget_limit (b : ℕ→ℕ) (ht:∀ k,b k≤2^k) (path:∀ k,b (k+1)=b k+b k ∨ b (k+1)=b k+b k+1) :
    ∃ l,Tendsto (fun k=>slotLog k (b k)) atTop (𝓝 l) := by
  refine bounded_almost_mono (e:=loss) ?_ ?_ loss_summable ?_
  · intro k
    unfold slotLog
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    exact Real.log_nonpos (by exact_mod_cast Z_nonneg k (b k)) (by exact_mod_cast Z_le_one k (b k))
  · intro k; unfold loss; positivity
  · exact fun k=>rate_step (ht _) (ht _) (path _)


private noncomputable def atomLog (k t : ℕ) := Real.log (averageAtom k t:ℝ)/(2:ℝ)^k
noncomputable def chooseLog (k t : ℕ) := Real.log ((2^k).choose t:ℝ)/(2:ℝ)^k

private theorem decompose_log {k t : ℕ} (h:t≤2^k) : slotLog k t=atomLog k t+chooseLog k t := by
  unfold slotLog atomLog chooseLog averageAtom
  push_cast
  have cp : (0:ℝ)<(2^k).choose t := by exact_mod_cast Nat.choose_pos h
  have zp : (0:ℝ)<(Z k t:ℝ) := by exact_mod_cast Z_pos h
  rw [Real.log_div zp.ne' cp.ne']; ring

private theorem log_modulus {k s t : ℕ} (hs:s≤2^k) (ht:t≤2^k) :
    |atomLog k s-atomLog k t|≤|(s:ℝ)/2^k-(t:ℝ)/2^k| *Real.log 4 := by
  have v := log_average_lipschitz hs ht
  unfold atomLog
  rw [←sub_div,abs_div,←sub_div,abs_div,abs_of_pos (by positivity : 0<(2:ℝ)^k)]
  calc
    _ ≤ (|(s:ℝ)-t| *Real.log 4)/(2:ℝ)^k := div_le_div_of_nonneg_right v (by positivity)
    _ = _ := by ring

theorem chooseLog_limit (t : ℕ→ℕ) (ht:∀ k,t k≤2^k) (α : ℝ)
    (frac : Tendsto (fun k:ℕ=>(t k:ℝ)/(2:ℝ)^k) atTop (𝓝 α)) :
    Tendsto (fun k=>chooseLog k (t k)) atTop (𝓝 (Real.binEntropy α)) := by
  have e : Tendsto (fun k : ℕ=>((k:ℝ)+1)*Real.log 2/(2:ℝ)^k) atTop (𝓝 0) := by
    have geom : Tendsto (fun k:ℕ=>(1/2:ℝ)^k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have kg : Tendsto (fun k:ℕ=>(k:ℝ)*(1/2:ℝ)^k) atTop (𝓝 0) := by
      simpa using (summable_pow_mul_geometric_of_norm_lt_one 1 (r:=(1/2:ℝ)) (by norm_num)).tendsto_atTop_zero
    have z := (kg.add geom).mul_const (Real.log 2)
    simp only [add_zero,zero_mul] at z
    refine z.congr fun k=>?_
    rw [div_pow,one_pow];ring
  have entropy := (Real.binEntropy_continuous.tendsto α).comp frac
  have v (k : ℕ) := binomial_entropy_bounds (n:=2^k) (by positivity) (ht k)
  have lo := entropy.sub e
  simp only [sub_zero] at lo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le lo entropy
  · intro k
    have h := (v k).1
    push_cast at h
    have q : 1≤(2:ℝ)^k := one_le_pow₀ (by norm_num)
    have l := Real.log_le_log (by positivity : (0:ℝ)<2^k+1) (show (2:ℝ)^k+1≤2^(k+1) by rw [pow_succ]; linarith)
    rw [Real.log_pow] at l;push_cast at l
    change Real.binEntropy ((t k:ℝ)/(2:ℝ)^k)-_≤_
    unfold chooseLog
    apply (le_div_iff₀ (by positivity)).mpr
    field_simp
    linarith
  · intro k
    have h := (v k).2
    push_cast at h
    exact (div_le_iff₀ (by positivity)).mpr (by simpa [mul_comm] using h)

private noncomputable def floorBudget (α : ℝ) (k : ℕ) := ⌊(2:ℝ)^k*α⌋₊

private theorem floor_bounds {α : ℝ} (h : α∈Set.Icc 0 1) :
    (∀ k,floorBudget α k≤2^k) ∧
    (∀ k,floorBudget α (k+1)=floorBudget α k+floorBudget α k ∨
      floorBudget α (k+1)=floorBudget α k+floorBudget α k+1) ∧
    Tendsto (fun k:ℕ=>(floorBudget α k:ℝ)/(2:ℝ)^k) atTop (𝓝 α) := by
  have hi (k : ℕ) : (floorBudget α k:ℝ)≤2^k*α := Nat.floor_le (mul_nonneg (by positivity) h.1)
  have lo (k : ℕ) : (2:ℝ)^k*α<floorBudget α k+1 := Nat.lt_floor_add_one _
  refine ⟨fun k=>Nat.floor_le_of_le (by push_cast; nlinarith [mul_le_mul_of_nonneg_left h.2 (by positivity : 0≤(2:ℝ)^k)]),?_,?_⟩
  · intro k
    have l := lo k; have u := hi k
    have ll := lo (k+1);have uu := hi (k+1)
    rw [pow_succ] at ll uu
    have a : floorBudget α k+floorBudget α k≤floorBudget α (k+1) := by
      by_contra! v
      have z : (floorBudget α (k+1):ℝ)+1≤floorBudget α k+floorBudget α k := by exact_mod_cast v
      nlinarith
    have b : floorBudget α (k+1)≤floorBudget α k+floorBudget α k+1 := by
      by_contra! v
      have z : (floorBudget α k:ℝ)+floorBudget α k+1+1≤floorBudget α (k+1) := by exact_mod_cast v
      nlinarith
    omega
  · have geom : Tendsto (fun k:ℕ=>(1/2:ℝ)^k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have below := (tendsto_const_nhds (x:=α)).sub geom
    simp only [sub_zero] at below
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le below tendsto_const_nhds
    · intro k
      change α-(1/2:ℝ)^k≤(floorBudget α k:ℝ)/(2:ℝ)^k
      rw [le_div_iff₀ (by positivity),div_pow,one_pow,sub_mul,one_div_mul_cancel (by positivity : (2:ℝ)^k≠0)]
      linarith [lo k]
    · intro k
      apply (div_le_iff₀ (by positivity)).mpr
      simpa [mul_comm] using hi k

/-- All integer sequences approaching a fixed expansion fraction have the
same limiting Yule log probability per baseline slot. -/
theorem yule_fraction_exists {α : ℝ} (h : α∈Set.Icc 0 1) :
    ∃ l:ℝ, ∀ t : ℕ→ℕ, (∀ k,t k≤2^k) →
      Tendsto (fun k:ℕ=>(t k:ℝ)/(2:ℝ)^k) atTop (𝓝 α) →
      Tendsto (fun k=>slotLog k (t k)) atTop (𝓝 l) := by
  obtain ⟨valid,path,frac⟩ := floor_bounds h
  obtain ⟨l,can⟩ := binary_budget_limit _ valid path
  refine ⟨l,?_⟩
  intro t ht ft
  have norm : Tendsto (fun k=>atomLog k (t k)-atomLog k (floorBudget α k)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have z := (ft.sub frac).abs.mul_const (Real.log 4)
    simp only [sub_self,abs_zero,zero_mul] at z
    exact squeeze_zero (fun _=>norm_nonneg _) (fun k=>log_modulus (ht k) (valid k)) z
  have v := (can.sub (chooseLog_limit _ valid α frac)).add norm
  have out := v.add (chooseLog_limit t ht α ft)
  simp only [sub_add_cancel,add_zero] at out
  refine out.congr fun k=>?_
  rw [decompose_log (valid k),decompose_log (ht k)];ring

noncomputable def fractionRate (α : ℝ) :=
  if h:α∈Set.Icc (0:ℝ) 1 then Classical.choose (yule_fraction_exists h) else 0

theorem yule_fraction_rate {α : ℝ} (h : α∈Set.Icc (0:ℝ) 1) (t : ℕ→ℕ) (ht:∀ k,t k≤2^k)
    (frac : Tendsto (fun k:ℕ=>(t k:ℝ)/(2:ℝ)^k) atTop (𝓝 α)) :
    Tendsto (fun k=>slotLog k (t k)) atTop (𝓝 (fractionRate α)) := by
  rw [fractionRate,dif_pos h];exact (Classical.choose_spec (yule_fraction_exists h)) t ht frac


/-- Stronger than continuity: after the entropy contribution is subtracted,
the limiting log probability is Lipschitz with constant log 4. -/
theorem rate_modulus {α β : ℝ} (ha : α∈Set.Icc 0 1) (hb : β∈Set.Icc 0 1) :
    |(fractionRate α-Real.binEntropy α)-(fractionRate β-Real.binEntropy β)| ≤ |α-β| * Real.log 4 := by
  have h (x : ℝ) (hx : x∈Set.Icc 0 1) : Tendsto (fun k=>atomLog k (floorBudget x k)) atTop
      (𝓝 (fractionRate x-Real.binEntropy x)) := by
    obtain ⟨valid,_,fr⟩ := floor_bounds hx
    have T := (yule_fraction_rate hx _ valid fr).sub (chooseLog_limit _ valid x fr)
    refine T.congr fun k=>?_
    rw [decompose_log (valid k)];ring
  obtain ⟨va,_,fa⟩ := floor_bounds ha
  obtain ⟨vb,_,fb⟩ := floor_bounds hb
  exact le_of_tendsto_of_tendsto' ((h _ ha).sub (h _ hb)).abs ((fa.sub fb).abs.mul_const (Real.log 4))
    (fun k=>log_modulus (va k) (vb k))

theorem rate_continuous : ContinuousOn fractionRate (Set.Icc (0:ℝ) 1) := by
  let K : NNReal := ⟨Real.log 4,by positivity⟩
  have lip : LipschitzOnWith K (fun p=>fractionRate p-Real.binEntropy p) (Set.Icc (0:ℝ) 1) :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy=>by
      change dist (fractionRate x-Real.binEntropy x) (fractionRate y-Real.binEntropy y) ≤ Real.log 4*dist x y
      rw [Real.dist_eq,Real.dist_eq,mul_comm];exact rate_modulus hx hy
  have s := lip.continuousOn.add Real.binEntropy_continuous.continuousOn
  simpa using s

private theorem combine_step {k t u : ℕ} (ht:t≤2^k) (hu:u≤2^k) :
    (slotLog k t+slotLog k u)/2-loss k≤slotLog (k+1) (t+u) := by
  have r : (t:ℚ)≤2^k := by exact_mod_cast ht
  have v : (u:ℚ)≤2^k := by exact_mod_cast hu
  have qp : 1≤(2:ℚ)^k := one_le_pow₀ (by norm_num)
  have den : 0<(2:ℚ)^(k+1)+(t+u)-1 := by
    rw [pow_succ]; linarith [show 0≤(t:ℚ) by positivity,show 0≤(u:ℚ) by positivity]
  have l : Z k t*Z k u≤∑ p∈antidiagonal (t+u),Z k p.1*Z k p.2 :=
    single_le_sum (fun i _=>mul_nonneg (Z_nonneg ..) (Z_nonneg ..)) (show (t,u)∈antidiagonal (t+u) by simp)
  have lo : Z k t*Z k u/(4*(2:ℚ)^k)≤Z (k+1) (t+u) := by
    rw [Z];push_cast
    calc
      _ ≤ (Z k t*Z k u)/((2:ℚ)^(k+1)+(t+u)-1) := by
        apply div_le_div_of_nonneg_left (mul_nonneg (Z_nonneg ..) (Z_nonneg ..)) den
        rw [pow_succ];linarith
      _ ≤ _ := div_le_div_of_nonneg_right l den.le
  have big : (Z k t:ℝ)*(Z k u:ℝ)/(4*(2:ℝ)^k)≤(Z (k+1) (t+u):ℝ) := by exact_mod_cast lo
  have atp : (0:ℝ)<(Z k t:ℝ) := by exact_mod_cast Z_pos ht
  have btp : (0:ℝ)<(Z k u:ℝ) := by exact_mod_cast Z_pos hu
  have lg := Real.log_le_log (by positivity) big
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul atp.ne' btp.ne',
    Real.log_mul (by norm_num) (by positivity),Real.log_pow] at lg
  have two : Real.log 4=2*Real.log 2 := by convert Real.log_pow (2:ℝ) 2 using 1;norm_num
  rw [two] at lg
  unfold slotLog loss
  calc
    _ = (Real.log (Z k t:ℝ)+Real.log (Z k u:ℝ)-(2*(k:ℝ)+5)*Real.log 2)/(2:ℝ)^(k+1) := by
      rw [pow_succ];field_simp
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [show 0≤(k:ℝ)*Real.log 2 by positivity,show 0≤Real.log 2 by positivity]

theorem rate_midpoint {a b : ℝ} (ha:a∈Set.Icc 0 1) (hb:b∈Set.Icc 0 1) :
    (fractionRate a+fractionRate b)/2≤fractionRate ((a+b)/2) := by
  obtain ⟨va,_,fa⟩ := floor_bounds ha
  obtain ⟨vb,_,fb⟩ := floor_bounds hb
  let m : ℕ→ℕ := fun k=>if k=0 then 0 else floorBudget a (k-1)+floorBudget b (k-1)
  have ms (k : ℕ) : m (k+1)=floorBudget a k+floorBudget b k := by simp [m]
  have cap : ∀ k,m k≤2^k := by
    intro k;cases k with
    | zero => simp [m]
    | succ k => rw [ms,pow_succ]; linarith [va k,vb k]
  have mix : (a+b)/2∈Set.Icc (0:ℝ) 1 := ⟨by linarith [ha.1,hb.1],by linarith [ha.2,hb.2]⟩
  have fl : Tendsto (fun k:ℕ=>(m k:ℝ)/(2:ℝ)^k) atTop (𝓝 ((a+b)/2)) := by
    rw [←tendsto_add_atTop_iff_nat 1]
    refine ((fa.add fb).div_const 2).congr fun k=>?_
    rw [ms,pow_succ];push_cast;ring
  have out := (yule_fraction_rate mix m cap fl).comp (tendsto_add_atTop_nat 1)
  have fromParents := (((yule_fraction_rate ha _ va fa).add (yule_fraction_rate hb _ vb fb)).div_const 2).sub
    loss_summable.tendsto_atTop_zero
  simp only [sub_zero] at fromParents
  exact le_of_tendsto_of_tendsto' fromParents out (fun k=>by simpa [Function.comp_def,ms] using combine_step (va k) (vb k))

theorem rate_zero : fractionRate 0 = -(∑' r,dyadicTerm r) := by
  have h := yule_fraction_rate (show (0:ℝ)∈Set.Icc 0 1 by norm_num) (fun _=>0) (fun _=>Nat.zero_le _)
    (by simp)
  exact tendsto_nhds_unique h dyadic_yule_rate

theorem rate_one : fractionRate 1=2*fractionRate 0 := by
  have pos : (1:ℝ)∈Set.Icc 0 1 := by norm_num
  have h := yule_fraction_rate pos (fun k=>2^k) (fun _=>le_rfl)
    (by simp)
  have z := (dyadic_yule_rate.comp (tendsto_add_atTop_nat 1)).const_mul 2
  rw [←rate_zero] at z
  apply tendsto_nhds_unique h
  refine z.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have eq₁ := yule_minimum (t:=2^k) hk le_rfl
  have eq₂ := yule_minimum (k:=k+1) (t:=0) (by omega) (Nat.zero_le _)
  have eq : Z k (2^k)=Z (k+1) 0 := by
    rw [←eq₁,←eq₂,pow_succ,Nat.mul_two,Nat.add_zero]
  change 2*(Real.log (Z (k+1) 0:ℝ)/(2:ℝ)^(k+1))=_
  unfold slotLog
  rw [eq,pow_succ];ring


private def blend (v a b : ℝ) := (1-v)*a+v*b

private theorem blend_unit {v a b : ℝ} (hv:v∈Set.Icc 0 1) (ha:a∈Set.Icc 0 1) (hb:b∈Set.Icc 0 1) :
    blend v a b∈Set.Icc 0 1 := by
  have p : 0≤1-v := sub_nonneg.mpr hv.2
  exact ⟨add_nonneg (mul_nonneg p ha.1) (mul_nonneg hv.1 hb.1),by
    unfold blend; linarith [mul_le_mul_of_nonneg_left ha.2 p,mul_le_mul_of_nonneg_left hb.2 hv.1]⟩

private theorem dyadic_blend {a b : ℝ} (ha:a∈Set.Icc 0 1) (hb:b∈Set.Icc 0 1)
    (k n : ℕ) (hn:n≤2^k) : blend ((n:ℝ)/2^k) (fractionRate a) (fractionRate b) ≤
      fractionRate (blend ((n:ℝ)/2^k) a b) := by
  have good {k x : ℕ} (h:x≤2^k) : (x:ℝ)/2^k∈Set.Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast h)⟩
  induction k generalizing n with
  | zero => interval_cases n <;> simp [blend]
  | succ k ih =>
    let l := n/2
    let r := n-l
    have eq : l+r=n := by dsimp [l,r];omega
    rw [pow_succ] at hn
    have hl : l≤2^k := by dsimp [l];omega
    have hr : r≤2^k := by dsimp [l,r];omega
    have mean (x y : ℝ) : (blend ((l:ℝ)/2^k) x y+blend ((r:ℝ)/2^k) x y)/2=blend ((n:ℝ)/2^(k+1)) x y := by
      rw [←eq,Nat.cast_add,pow_succ];unfold blend;ring
    have grow := rate_midpoint (blend_unit (good hl) ha hb) (blend_unit (good hr) ha hb)
    rw [mean] at grow
    rw [←mean]
    exact le_trans (by linarith [ih _ hl,ih _ hr]) grow

theorem rate_concave : ConcaveOn ℝ (Set.Icc (0:ℝ) 1) fractionRate := by
  refine ⟨convex_Icc ..,?_⟩
  intro x hx y hy a b ha hb ab
  have unit : b∈Set.Icc (0:ℝ) 1 := ⟨hb,by linarith⟩
  obtain ⟨valid,_,fr⟩ := floor_bounds unit
  let v := fun k : ℕ=>(floorBudget b k:ℝ)/(2:ℝ)^k
  have blendLim (m n : ℝ) : Tendsto (fun k=>blend (v k) m n) atTop (𝓝 (blend b m n)) :=
    (((tendsto_const_nhds (x:=(1:ℝ))).sub fr).mul_const m).add (fr.mul_const n)
  have inSet (k : ℕ) : v k∈Set.Icc (0:ℝ) 1 := ⟨by dsimp [v]; positivity,by
    dsimp [v]; apply (div_le_one (by positivity)).mpr;exact_mod_cast valid k⟩
  have withIn : Tendsto (fun k=>blend (v k) x y) atTop (𝓝[Set.Icc (0:ℝ) 1] (blend b x y)) :=
    tendsto_nhdsWithin_iff.mpr ⟨blendLim x y,Eventually.of_forall (fun k=>blend_unit (inSet k) hx hy)⟩
  have out := (rate_continuous _ (blend_unit unit hx hy)).tendsto.comp withIn
  have yes := le_of_tendsto_of_tendsto' (blendLim (fractionRate x) (fractionRate y)) out (fun k=>dyadic_blend hx hy _ _ (valid k))
  simpa [blend,show 1-b=a by linarith] using yes

end SackinProbabilities
