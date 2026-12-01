import SackinProbabilities
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecificLimits.Normed

namespace SackinProbabilities
open Finset Filter Topology Real

private def binTerm (n t j : ℕ) : ℝ := n.choose j*(t:ℝ)^j*((n-t:ℕ):ℝ)^(n-j)

private theorem binTerm_step {n t j : ℕ} (hj : j<n) :
    binTerm n t (j+1)*(j+1)*(n-t:ℕ)=binTerm n t j*(n-j:ℕ)*t := by
  have rel : (n.choose (j+1):ℝ)*(j+1)=(n.choose j:ℝ)*(n-j:ℕ) := by
    exact_mod_cast Nat.choose_succ_right_eq n j
  have powEq : n-j=n-(j+1)+1 := by omega
  unfold binTerm
  rw [pow_succ (t:ℝ) j]
  rw [show ((n-t:ℕ):ℝ)^(n-j)=((n-t:ℕ):ℝ)^(n-(j+1))*(n-t:ℕ) by rw [powEq,pow_succ]]
  linear_combination ((t:ℝ)^j*t*((n-t:ℕ):ℝ)^(n-(j+1))*((n-t:ℕ):ℝ)) * rel

private theorem binTerm_mode {n t : ℕ} (ht : 0<t) (hi : t<n) (j : ℕ) (hj : j≤n) :
    binTerm n t j≤binTerm n t t := by
  have bpos : (0:ℝ)<(n-t:ℕ) := by exact_mod_cast (by omega : 0<n-t)
  have step (i : ℕ) (hin : i<n) :
      (i<t → binTerm n t i≤binTerm n t (i+1)) ∧ (t ≤ i → binTerm n t (i+1)≤binTerm n t i) := by
    have rel := binTerm_step (t:=t) hin
    have m0 : 0≤binTerm n t i := by unfold binTerm; positivity
    have nt : ((n-t:ℕ):ℝ)=n-t := Nat.cast_sub (by omega)
    have ni : ((n-i:ℕ):ℝ)=n-i := Nat.cast_sub (by omega)
    have fac : 0<((i:ℝ)+1)*(n-t:ℕ) := mul_pos (by positivity) bpos
    have pres (a b : ℝ) : a*((i:ℝ)+1)*(n-t:ℕ)≤b*((i:ℝ)+1)*(n-t:ℕ) ↔ a≤b := by
      rw [mul_assoc,mul_assoc,mul_le_mul_right fac]
    constructor
    · intro lt
      apply (pres _ _).mp
      rw [rel,nt,ni]
      have s : (i:ℝ)+1≤t := by exact_mod_cast lt
      have k := mul_le_mul_of_nonneg_left s (show 0≤(n:ℝ) by positivity)
      have d : ((i:ℝ)+1)*(n-t)≤(n-i)*t := by nlinarith [show 0≤(t:ℝ) by positivity]
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left d m0
    · intro le
      apply (pres _ _).mp
      rw [rel,nt,ni]
      have s : (t:ℝ) ≤ i := by exact_mod_cast le
      have tc : (t:ℝ)≤n := by exact_mod_cast hi.le
      have k := mul_le_mul_of_nonneg_left s (show 0≤(n:ℝ) by positivity)
      have d : ((n:ℝ)-i)*t≤(i+1)*(n-t) := by nlinarith
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left d m0
  by_cases le : j≤t
  · obtain ⟨d,ed⟩ := Nat.exists_eq_add_of_le le
    have bound : ∀ d, j+d≤t → binTerm n t j≤binTerm n t (j+d) := by
      intro x
      induction x with
      | zero => simp
      | succ x ih =>
        intro hx
        exact le_trans (ih (by omega)) ((step _ (by omega)).1 (by omega))
    exact ed ▸ bound d (by omega)
  · obtain ⟨d,ed⟩ := Nat.exists_eq_add_of_le (by omega : t≤j)
    have bound : ∀ d, t+d≤n → binTerm n t (t+d)≤binTerm n t t := by
      intro x
      induction x with
      | zero => simp
      | succ x ih =>
        intro hx
        exact le_trans ((step (t+x) (by omega)).2 (by omega)) (ih (by omega))
    simpa [ed] using bound d (by omega)

private theorem binTerm_sum {n t : ℕ} (ht : t≤n) :
    (∑ j∈range (n+1),binTerm n t j)=(n:ℝ)^n := by
  have eq : (t:ℝ)+((n-t:ℕ):ℝ)=n := by rw [Nat.cast_sub ht]; ring
  rw [←eq,add_pow]
  apply sum_congr rfl
  intro i _
  unfold binTerm
  ring

/-- Finite entropy error, valid even for proportions zero and one. -/
theorem binomial_entropy_bounds {n t : ℕ} (hn : 0<n) (ht : t≤n) :
    (n:ℝ)*Real.binEntropy (t/n)-Real.log (n+1) ≤ Real.log (n.choose t) ∧
    Real.log (n.choose t)≤(n:ℝ)*Real.binEntropy (t/n) := by
  have nn : (0:ℝ)<n := by exact_mod_cast hn
  have lg : 0≤Real.log (n+1:ℝ) := Real.log_nonneg (by linarith)
  by_cases z : t=0
  · subst t; simp [lg]
  by_cases eq : t=n
  · subst t; simp [nn.ne',lg]
  have tp : 0<t := by omega
  have ti : t<n := by omega
  have bpos : 0<(n-t:ℕ) := by omega
  have mode (j : ℕ) (hj : j∈range (n+1)) := binTerm_mode tp ti j (by have := mem_range.mp hj; omega)
  have lo : (n:ℝ)^n≤(n+1)*binTerm n t t := by
    rw [←binTerm_sum ht]
    calc
      _ ≤ ∑ _j∈range (n+1),binTerm n t t := sum_le_sum mode
      _ = _ := by simp
  have high : binTerm n t t≤(n:ℝ)^n := by
    rw [←binTerm_sum ht]
    exact single_le_sum (fun j _=>by unfold binTerm; positivity) (mem_range.mpr (by omega))
  have cp : (0:ℝ)<n.choose t := by exact_mod_cast Nat.choose_pos ht
  have tt : (0:ℝ)<t := by exact_mod_cast tp
  have bb : (0:ℝ)<(n-t:ℕ) := by exact_mod_cast bpos
  have bp : 0<binTerm n t t := by unfold binTerm; positivity
  have loglo := Real.log_le_log (pow_pos nn n) lo
  have loghi := Real.log_le_log bp high
  have logterm : Real.log (binTerm n t t) = Real.log (n.choose t)+(t:ℝ)*Real.log t+
      ((n-t:ℕ):ℝ)*Real.log (n-t:ℕ) := by
    unfold binTerm
    rw [Real.log_mul (mul_ne_zero cp.ne' (pow_ne_zero _ tt.ne')) (pow_ne_zero _ bb.ne'),
      Real.log_mul cp.ne' (pow_ne_zero _ tt.ne'),Real.log_pow,Real.log_pow]
  rw [Real.log_pow,Real.log_mul (by positivity) bp.ne',logterm] at loglo
  rw [Real.log_pow,logterm] at loghi
  have ent : (n:ℝ)*Real.binEntropy (t/n)=(n:ℝ)*Real.log n-(t:ℝ)*Real.log t-((n-t:ℕ):ℝ)*Real.log (n-t:ℕ) := by
    have diff : 1-(t:ℝ)/n=((n-t:ℕ):ℝ)/n := by rw [Nat.cast_sub ht]; field_simp
    rw [Real.binEntropy,Real.log_inv,Real.log_inv,diff,Real.log_div tt.ne' nn.ne',Real.log_div bb.ne' nn.ne',Nat.cast_sub ht]
    field_simp
    ring
  rw [ent]
  constructor <;> linarith


private theorem catalan_log_bounds {m : ℕ} (hm : 0<m) :
    (m:ℝ)*Real.log 4-Real.log (2*m+1)-Real.log (m+1)≤Real.log (catalan m) ∧
    Real.log (catalan m)≤(m:ℝ)*Real.log 4 := by
  have mp : (0:ℝ)<m := by exact_mod_cast hm
  have eq : (m:ℝ)/(2*m)=2⁻¹ := by field_simp; ring
  have b := binomial_entropy_bounds (n:=2*m) (t:=m) (by omega) (by omega)
  push_cast at b
  rw [eq,Real.binEntropy_two_inv] at b
  have cp : 0<catalan m := by
    apply Nat.pos_of_ne_zero
    intro z
    have hh := succ_mul_catalan_eq_centralBinom m
    rw [Nat.centralBinom,z,mul_zero] at hh
    exact (Nat.ne_of_gt (Nat.choose_pos (by omega : m≤2*m))) hh.symm
  have cm : (0:ℝ)<catalan m := by exact_mod_cast cp
  have id : (2*m).choose m = (m+1)*catalan m := (succ_mul_catalan_eq_centralBinom m).symm
  rw [id] at b
  push_cast at b
  rw [Real.log_mul (by positivity) cm.ne'] at b
  have four : Real.log 4=2*Real.log 2 := by convert Real.log_pow (2:ℝ) 2 using 1; norm_num
  rw [four]
  have poslog : 0≤Real.log (m+1:ℝ) := Real.log_nonneg (by linarith)
  constructor <;> linarith

/-- Quantified finite approximation to the PDA log probability per dyadic slot. -/
theorem pda_log_error {k t : ℕ} (hk : 1≤k) (ht : t≤2^k) :
    |Real.log (pdaMinimum (2^k+t-1):ℝ)-(2:ℝ)^k*Real.binEntropy ((t:ℝ)/2^k)+
        ((2:ℝ)^k+t)*Real.log 4| ≤ (3*(k+3):ℝ)*Real.log 2+Real.log 4 := by
  let q := 2^k
  let m := q+t-1
  have qpos : 0<q := by dsimp [q]; positivity
  have qtwo : 2≤q := by simpa [q] using Nat.pow_le_pow_right (by decide : 0<2) hk
  have sz : m+1=q+t := by dsimp [m]; omega
  have mp : 0<m := by omega
  have cm : (0:ℝ)<catalan m := by
    have ce := succ_mul_catalan_eq_centralBinom m
    have bp := Nat.choose_pos (by omega : m≤2*m)
    rw [Nat.centralBinom] at ce
    by_contra! b
    have : catalan m=0 := by exact_mod_cast (le_antisymm b (by positivity))
    rw [this,mul_zero] at ce; omega
  have cp : (0:ℝ)<q.choose t := by exact_mod_cast Nat.choose_pos ht
  have qeq : (q:ℝ)=2^k := by simp [q]
  have neq : (m:ℝ)+1=(q:ℝ)+t := by exact_mod_cast sz
  have U := binomial_entropy_bounds qpos ht
  have V := catalan_log_bounds mp
  have qreal : 1≤(q:ℝ) := by exact_mod_cast qpos
  have treal : (t:ℝ)≤q := by exact_mod_cast ht
  have bound (x : ℝ) (hx : 0<x) (hu : x≤8*q) : Real.log x≤(k+3)*Real.log 2 := by
    have eq : (8:ℝ)*q=2^(k+3) := by rw [qeq,pow_add]; ring
    have l := Real.log_le_log hx hu
    rw [eq,Real.log_pow] at l
    push_cast at l; exact l
  have b₁ := bound (q+1) (by positivity) (by linarith)
  have b₂ := bound (2*m+1) (by positivity) (by linarith)
  have b₃ := bound (m+1) (by positivity) (by linarith)
  have lp : 0≤Real.log 2 := by positivity
  have lq : 0≤Real.log 4 := by positivity
  rw [pda_minimum hk ht]
  push_cast
  change |Real.log ((q.choose t : ℝ)/catalan m)-_+_|≤_
  rw [Real.log_div cp.ne' cm.ne',←qeq,abs_le]
  constructor <;> nlinarith

/-- Full PDA rate across every sequence of integer budgets converging to a
fixed fraction, including both ends of the dyadic interval. -/
theorem pda_fraction_rate (t : ℕ→ℕ) (ht : ∀ k,t k≤2^k) (α : ℝ)
    (frac : Tendsto (fun k:ℕ=>(t k:ℝ)/(2:ℝ)^k) atTop (𝓝 α)) :
    Tendsto (fun k:ℕ=>Real.log (pdaMinimum (2^k+t k-1):ℝ)/(2:ℝ)^k) atTop
      (𝓝 (Real.binEntropy α-(1+α)*Real.log 4)) := by
  have geom : Tendsto (fun k:ℕ=>(1/2:ℝ)^k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have kg : Tendsto (fun k:ℕ=>(k:ℝ)*(1/2:ℝ)^k) atTop (𝓝 0) := by
    simpa using (summable_pow_mul_geometric_of_norm_lt_one 1 (r:=(1/2:ℝ)) (by norm_num)).tendsto_atTop_zero
  have rem : Tendsto (fun k:ℕ=>(3*((k:ℝ)+3)*Real.log 2+Real.log 4)/(2:ℝ)^k) atTop (𝓝 0) := by
    have z := ((kg.const_mul (3*Real.log 2)).add (geom.const_mul (9*Real.log 2+Real.log 4)))
    simp only [mul_zero,add_zero] at z
    refine z.congr fun k=>?_
    rw [div_pow,one_pow]
    ring
  have dev : Tendsto (fun k:ℕ=>Real.log (pdaMinimum (2^k+t k-1):ℝ)/(2:ℝ)^k-
      (Real.binEntropy ((t k:ℝ)/2^k)-(1+(t k:ℝ)/2^k)*Real.log 4)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ rem
    filter_upwards [eventually_ge_atTop 1] with k hk
    have h := pda_log_error hk (ht k)
    have eq : Real.log (pdaMinimum (2^k+t k-1):ℝ)/(2:ℝ)^k-
        (Real.binEntropy ((t k:ℝ)/2^k)-(1+(t k:ℝ)/2^k)*Real.log 4) =
        (Real.log (pdaMinimum (2^k+t k-1):ℝ)-(2:ℝ)^k*Real.binEntropy ((t k:ℝ)/2^k)+
        ((2:ℝ)^k+t k)*Real.log 4)/(2:ℝ)^k := by field_simp;ring
    rw [Real.norm_eq_abs,eq,abs_div,abs_of_pos (by positivity : 0<(2:ℝ)^k)]
    exact div_le_div_of_nonneg_right h (by positivity)
  have target := ((Real.binEntropy_continuous.tendsto _).comp frac).sub
    (((tendsto_const_nhds (x:=(1:ℝ))).add frac).mul_const (Real.log 4))
  simpa only [sub_add_cancel,zero_add,Function.comp_def] using dev.add target

end SackinProbabilities
