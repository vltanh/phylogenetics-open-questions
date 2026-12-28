import YuleRate

namespace SackinProbabilities.BlockRates
open Finset Filter Topology Real

private def conv (p : ℕ→ℝ) (t : ℕ) := ∑ i∈antidiagonal t,p i.1*p i.2
private def integral (L : ℕ) (p g : ℕ→ℝ) := ∑ i∈range (L+1),p i*g i

private theorem conv_integral (L : ℕ) (p g : ℕ→ℝ) (supp : ∀ j,L<j→p j=0) :
    integral (L+L) (conv p) g = ∑ a∈range (L+1),∑ b∈range (L+1),p a*p b*g (a+b) := by
  let T := range (L+1) ×ˢ range (L+1)
  have mp (i : ℕ×ℕ) (h:i∈T) : i.1+i.2∈range (L+L+1) := by
    obtain ⟨a,b⟩ := mem_product.mp h
    simp only [mem_range] at *;omega
  rw [←sum_product' (range (L+1)) (range (L+1)) (fun a b=>p a*p b*g (a+b))]
  change integral (L+L) (conv p) g=∑ i∈T,p i.1*p i.2*g (i.1+i.2)
  rw [←sum_fiberwise_of_maps_to mp]
  apply sum_congr rfl
  intro t ht
  rw [conv,sum_mul]
  let S := T.filter fun i=>i.1+i.2=t
  have sub : S⊆antidiagonal t := fun i h=>mem_antidiagonal.mpr (mem_filter.mp h).2
  trans ∑ i∈S,p i.1*p i.2*g t
  · symm
    apply sum_subset sub
    intro i hi no
    have eq := mem_antidiagonal.mp hi
    have bad : L < i.1 ∨ L < i.2 := by
      by_contra! h;exact no (mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,eq⟩)
    rcases bad with a|b <;> simp [supp _ ‹_›]
  · exact sum_congr rfl fun i h=>by rw [(mem_filter.mp h).2]

private def powers (p : ℕ→ℝ) : ℕ→ℕ→ℝ
  | 0 => p
  | k+1 => conv (powers p k)

private theorem powers_support {L : ℕ} {p : ℕ→ℝ} (s:∀ j,L<j→p j=0) :
    ∀ k j,L*2^k<j → powers p k j=0 := by
  intro k
  induction k with
  | zero => simpa [powers] using s
  | succ k ih =>
    intro j hj
    rw [powers,conv]; apply sum_eq_zero
    intro i h;have e := mem_antidiagonal.mp h
    have total : L*(2^k*2)<j := by simpa [pow_succ] using hj
    rw [←Nat.mul_assoc] at total
    by_cases a:L*2^k < i.1
    · rw [ih _ a,zero_mul]
    · rw [ih i.2 (by omega),mul_zero]

private theorem powers_pos {p : ℕ→ℝ} (h:∀ i,0≤p i) : ∀ k i,0≤powers p k i := by
  intro k;induction k with
  | zero => exact h
  | succ k ih => intro i;rw [powers,conv];exact sum_nonneg fun a _=>mul_nonneg (ih _) (ih _)

private theorem independent_moments {L : ℕ} {p : ℕ→ℝ} (supp:∀ i,L < i→p i=0)
    (mass:integral L p (fun _=>1)=1) (μ V : ℝ)
    (first:integral L p (fun i=>i)=μ) (second:integral L p (fun i=>((i:ℝ)-μ)^2)=V) (k : ℕ) :
    let m:ℝ:=2^k
    let M := L*2^k
    let P := powers p k
    integral M P (fun _=>1)=1 ∧ integral M P (fun i=>i)=m*μ ∧
    integral M P (fun i=>((i:ℝ)-m*μ)^2)=m*V := by
  induction k with
  | zero => simpa [powers] using And.intro mass (And.intro first second)
  | succ k ih =>
    let P := powers p k
    let M := L*2^k
    let m := (2:ℝ)^k
    obtain ⟨hi,hf,hv⟩ := ih
    have sp : ∀ i,M < i→P i=0 := powers_support supp k
    have i₀ : (∑ a∈range (M+1),P a)=1 := by simpa [integral,P,M] using hi
    have i₁ : (∑ a∈range (M+1),P a*a)=m*μ := hf
    have cen : (∑ a∈range (M+1),P a*(a-m*μ))=0 := by
      simp only [mul_sub,sum_sub_distrib,←sum_mul,i₀,i₁];ring
    have sq : (∑ a∈range (M+1),P a*(a-m*μ)^2)=m*V := hv
    have cap : L*2^(k+1)=M+M := by dsimp [M];rw [pow_succ,←Nat.mul_assoc,Nat.mul_two]
    dsimp only
    rw [cap]
    simp only [powers,pow_succ (2:ℝ)]
    constructor
    · rw [conv_integral M P _ sp];simp only [mul_one,←mul_sum,i₀]
    constructor
    · rw [conv_integral M P _ sp]
      have expand (a b : ℕ) : P a*P b*(a+b:ℕ)=P a*a*P b + P a*(P b*b) := by push_cast;ring
      simp only [expand,sum_add_distrib,←mul_sum,←sum_mul,i₀,i₁,mul_one,one_mul];dsimp [m];ring
    · rw [conv_integral M P _ sp]
      have expand (a b : ℕ) : P a*P b*((a+b:ℕ)-(2:ℝ)^k*2*μ)^2 =
          P a*(a-m*μ)^2*P b + P a*(P b*(b-m*μ)^2) +
          2*(P a*(a-m*μ))*(P b*(b-m*μ)) := by push_cast;dsimp [m];ring
      simp only [expand,sum_add_distrib,←mul_sum,←sum_mul,i₀,cen,sq,mul_one,one_mul,mul_zero,sum_const_zero,add_zero];dsimp [m];ring

/-- The positive coefficient polynomial at a given tilt. -/
noncomputable def polynomial (h : ℕ) (z : ℝ) := ∑ t∈range (2^h+1),(Z h t:ℝ)*z^t
private theorem poly_pos {h : ℕ} {z : ℝ} (hz:0<z) : 0<polynomial h z := by
  apply sum_pos
  · intro i hi
    have p : (0:ℝ)<(Z h i:ℝ) := by exact_mod_cast Z_pos (Nat.le_of_lt_succ (mem_range.mp hi))
    positivity
  · exact ⟨0,mem_range.mpr (Nat.zero_lt_succ _)⟩

private noncomputable def tilt (h : ℕ) (z : ℝ) (t : ℕ) := (Z h t:ℝ)*z^t/polynomial h z
noncomputable def tiltMean (h : ℕ) (z : ℝ) := integral (2^h) (tilt h z) (fun i=>i)

private theorem tilt_mass {h : ℕ} {z : ℝ} (hz:0<z) : integral (2^h) (tilt h z) (fun _=>1)=1 := by
  simp only [tilt,integral,mul_one,←sum_div]
  exact div_self (poly_pos hz).ne'

private theorem tilt_support (h : ℕ) (z : ℝ) {i : ℕ} (hi:2^h < i) : tilt h z i=0 := by simp [tilt,Z_outside hi]

private theorem tilt_nonneg (h : ℕ) {z : ℝ} (hz:0<z) (t : ℕ) : 0≤tilt h z t :=
  div_nonneg (mul_nonneg (by exact_mod_cast Z_nonneg h t) (pow_nonneg hz.le _)) (poly_pos hz).le

private theorem tilted_coefficient {h : ℕ} {z : ℝ} (j t : ℕ) :
    powers (tilt h z) j t = (blockCoefficient h j t:ℝ)*z^t/(polynomial h z)^(2^j) := by
  induction j generalizing t with
  | zero => simp [powers,blockCoefficient,tilt]
  | succ j ih =>
    rw [powers,conv,blockCoefficient,convolution]
    push_cast
    rw [sum_mul,sum_div]
    apply sum_congr rfl
    intro i hI
    have eq := mem_antidiagonal.mp hI
    rw [ih,ih,←eq,pow_add,pow_succ (2:ℕ),pow_mul]
    ring

/-- There is a single integer budget with polynomially large probability and
within two standard deviations (with one unit of slack) of the mean. -/
private theorem typical (M : ℕ) (p : ℕ→ℝ) (nonneg:∀ i,0≤p i) (μ w : ℝ) (wp:0<w)
    (mass:integral M p (fun _=>1)=1) (moment:integral M p (fun i=>((i:ℝ)-μ)^2)≤w) :
    ∃ t≤M,1/(2*((M:ℝ)+1))≤p t ∧ ((t:ℝ)-μ)^2≤4*w := by
  by_contra! none
  have bound (i : ℕ) (hi:i∈range (M+1)) :
      p i≤1/(2*((M:ℝ)+1))+p i*((i:ℝ)-μ)^2/(4*w) := by
    by_cases lt:p i<1/(2*((M:ℝ)+1))
    · have v := div_nonneg (mul_nonneg (nonneg i) (sq_nonneg ((i:ℝ)-μ))) (by positivity : (0:ℝ)≤4*w)
      linarith
    · have bad := none i (Nat.le_of_lt_succ (mem_range.mp hi)) (le_of_not_gt lt)
      have bigger : p i≤p i*((i:ℝ)-μ)^2/(4*w) := (le_div_iff₀ (by positivity)).mpr (by
        have := mul_le_mul_of_nonneg_left bad.le (nonneg i);linarith)
      linarith [show 0<1/(2*((M:ℝ)+1)) by positivity]
  have all := sum_le_sum bound
  simp only [integral,mul_one] at mass
  rw [mass,sum_add_distrib,←sum_div] at all
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at all
  have eq : ((M:ℝ)+1)*1/(2*((M:ℝ)+1))=1/2 := by field_simp;ring
  rw [eq,←sum_div] at all
  have up := div_le_div_of_nonneg_right moment (by positivity : 0≤4*w)
  have e : w/(4*w)=1/4 := by field_simp;ring
  rw [e] at up
  change (∑ i∈range (M+1),p i*((i:ℝ)-μ)^2)/(4*w)≤1/4 at up
  linarith


private theorem inverse_geom : Tendsto (fun j : ℕ=>(1:ℝ)/(2:ℝ)^j) atTop (𝓝 0) := by
  simpa [div_pow] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1:ℝ)/2<1))

private theorem log_poly_error (L : ℕ) :
    Tendsto (fun j:ℕ=>Real.log (2*((L:ℝ)*2^j+1))/(2:ℝ)^j) atTop (𝓝 0) := by
  have rg : Tendsto (fun j:ℕ=>(j:ℝ)*(1/(2:ℝ)^j)) atTop (𝓝 0) := by
    simpa [div_pow] using (summable_pow_mul_geometric_of_norm_lt_one 1 (r:=(1/2:ℝ)) (by norm_num)).tendsto_atTop_zero
  have high := (inverse_geom.const_mul (Real.log (2*(L+1:ℝ)))).add (rg.mul_const (Real.log 2))
  simp only [mul_zero,zero_mul,add_zero] at high
  apply squeeze_zero _ _ high
  · intro j;apply div_nonneg (Real.log_nonneg _) (by positivity);linarith [show 0≤(L:ℝ)*2^j by positivity]
  · intro j
    have p : 1≤(2:ℝ)^j := one_le_pow₀ (by norm_num)
    have a : 2*((L:ℝ)*2^j+1)≤(2*((L:ℝ)+1))*2^j := by nlinarith
    have loga := Real.log_le_log (by positivity) a
    rw [Real.log_mul (x:=2*((L:ℝ)+1)) (y:=(2:ℝ)^j) (by positivity) (by positivity),Real.log_pow] at loga
    calc
      _ ≤ (Real.log (2*(L+1:ℝ))+(j:ℝ)*Real.log 2)/2^j := div_le_div_of_nonneg_right loga (by positivity)
      _ = _ := by ring

/-- The tilted typical budget per bottom slot, with polynomially large
probability in the independent block experiment. -/
private theorem typical_sequence (h : ℕ) (z : ℝ) (hz:0<z) :
    ∃ t : ℕ→ℕ, (∀ j,t j≤2^h*2^j) ∧
      Tendsto (fun j=>(t j:ℝ)/(2:ℝ)^j) atTop (𝓝 (tiltMean h z)) ∧
      Tendsto (fun j=>Real.log (blockCoefficient h j (t j):ℝ)/(2:ℝ)^j) atTop
        (𝓝 (Real.log (polynomial h z) - tiltMean h z*Real.log z)) := by
  let L := 2^h
  let p := tilt h z
  let μ := tiltMean h z
  let V := integral L p (fun i=>((i:ℝ)-μ)^2)
  have vpos : 0≤V := sum_nonneg fun i _=>mul_nonneg (tilt_nonneg h hz i) (sq_nonneg _)
  have typ (j : ℕ) := independent_moments (L:=L) (p:=p) (fun i hi=>tilt_support h z hi) (tilt_mass hz) μ V rfl rfl j
  have exist (j : ℕ) : ∃ t≤L*2^j,1/(2*((L*2^j:ℕ)+1:ℝ))≤powers p j t ∧
      ((t:ℝ)-2^j*μ)^2 ≤4*((2:ℝ)^j*(V+1)) := by
    obtain ⟨mass,_,var⟩ := typ j
    apply typical _ _ (powers_pos (tilt_nonneg h hz) j) _ _ (by positivity) mass
    rw [var];nlinarith [show 0<(2:ℝ)^j by positivity]
  choose t cap prob err using exist
  have lim : Tendsto (fun j=>(t j:ℝ)/(2:ℝ)^j) atTop (𝓝 μ) := by
    have g := inverse_geom.const_mul (4*(V+1))
    simp only [mul_zero] at g
    have bound (j : ℕ) : ((t j:ℝ)/(2:ℝ)^j-μ)^2≤4*(V+1)*(1/2^j) := by
      have eq : ((t j:ℝ)/(2:ℝ)^j-μ)^2=((t j:ℝ)-2^j*μ)^2/((2:ℝ)^j)^2 := by field_simp
      rw [eq,div_le_iff₀ (by positivity)]
      calc
        _ ≤ _ := err j
        _ = _ := by field_simp;ring
    have small := squeeze_zero (fun j=>sq_nonneg ((t j:ℝ)/(2:ℝ)^j-μ)) bound g
    have absLim := Real.continuous_sqrt.continuousAt.tendsto.comp small
    have dif : Tendsto (fun j=>(t j:ℝ)/(2:ℝ)^j-μ) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simpa [Function.comp_def,Real.norm_eq_abs,Real.sqrt_sq_eq_abs] using absLim
    simpa using dif.add (tendsto_const_nhds (x:=μ))
  refine ⟨t,cap,lim,?_⟩
  have ppos (j : ℕ) : 0<powers p j (t j) := (by positivity : 0<1/(2*((L*2^j:ℕ)+1:ℝ))).trans_le (prob j)
  have ple (j : ℕ) : powers p j (t j)≤1 := by
    have mass := (typ j).1
    simp only [integral,mul_one] at mass
    rw [←mass]
    exact single_le_sum (fun i _=>powers_pos (tilt_nonneg h hz) j i) (mem_range.mpr (by have := cap j;omega))
  have zerl : Tendsto (fun j=>Real.log (powers p j (t j))/(2:ℝ)^j) atTop (𝓝 0) := by
    have lower := (log_poly_error L).neg
    simp only [neg_zero] at lower
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le lower tendsto_const_nhds
    · intro j
      have lt := Real.log_le_log (by positivity) (prob j)
      simp only [one_div,Real.log_inv,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at lt
      change -(Real.log (2*((L:ℝ)*2^j+1))/(2:ℝ)^j)≤_
      rw [←neg_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact lt
    · intro j
      exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (ppos j).le (ple j)) (by positivity)
  have val := (zerl.add (tendsto_const_nhds (x:=Real.log (polynomial h z)))).sub (lim.mul_const (Real.log z))
  simp only [zero_add] at val
  refine val.congr fun j=>?_
  change Real.log (powers (tilt h z) j (t j))/(2:ℝ)^j+Real.log (polynomial h z)
    -(t j:ℝ)/(2:ℝ)^j*Real.log z=_
  have coef : (0:ℝ)<(blockCoefficient h j (t j):ℝ) := by
    have ex := ppos j
    change 0<powers (tilt h z) j (t j) at ex
    rw [tilted_coefficient] at ex
    have u := (div_pos_iff_of_pos_right (pow_pos (poly_pos hz) _)).mp ex
    exact (mul_pos_iff_of_pos_right (pow_pos hz _)).mp u
  rw [tilted_coefficient,Real.log_div (mul_ne_zero coef.ne' (pow_ne_zero _ hz.ne')) (pow_ne_zero _ (poly_pos hz).ne'),
    Real.log_mul coef.ne' (pow_ne_zero _ hz.ne'),Real.log_pow,Real.log_pow]
  push_cast;field_simp;ring


noncomputable def attachmentTerm (b h i : ℕ) :=
  Real.log ((2:ℝ)^(h+i+1+b)-1)/(2:ℝ)^(h+i+1)

noncomputable def cost (b h : ℕ) := ∑' i,attachmentTerm b h i

private theorem attach_log (b h j : ℕ) :
    Real.log (attachmentProduct b h j:ℝ)/(2:ℝ)^(h+j)=∑ i∈range j,attachmentTerm b h i := by
  induction j with
  | zero => simp [attachmentProduct]
  | succ j ih =>
    have p : (0:ℝ)<(attachmentProduct b h j:ℝ) := by exact_mod_cast attach_pos b h j
    have pos : 0<(2:ℝ)^(h+j+1+b)-1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
    rw [attachmentProduct];push_cast
    rw [Real.log_mul (pow_ne_zero _ p.ne') pos.ne',Real.log_pow,sum_range_succ,←ih]
    unfold attachmentTerm;rw [show h+(j+1)=h+j+1 by omega,pow_succ (2:ℝ) (h+j)];ring

private theorem cost_summable (b h : ℕ) : Summable (attachmentTerm b h) := by
  have v := (summable_nat_add_iff (h+b)).mpr dyadic_summable
  refine (v.mul_left ((2:ℝ)^b)).congr fun i=>?_
  dsimp [dyadicTerm,attachmentTerm]
  rw [show i+(h+b)+1=h+i+1+b by omega,pow_add (2:ℝ) (h+i+1) b]
  field_simp;ring

private theorem cost_limit (b h : ℕ) : Tendsto
    (fun j=>Real.log (attachmentProduct b h j:ℝ)/(2:ℝ)^(h+j)) atTop (𝓝 (cost b h)) := by
  simp_rw [attach_log]
  exact (cost_summable b h).hasSum.tendsto_sum_nat

theorem cost_width (h : ℕ) : cost 1 h-cost 0 h≤Real.log 3/(2:ℝ)^h := by
  apply le_of_tendsto_of_tendsto' ((cost_limit 1 h).sub (cost_limit 0 h)) tendsto_const_nhds
  intro j
  have ratio : (attachmentProduct 1 h j:ℝ)≤(3:ℝ)^(2^j-1)*(attachmentProduct 0 h j:ℝ) := by exact_mod_cast attachment_ratio h j
  have p (b) : (0:ℝ)<(attachmentProduct b h j:ℝ) := by exact_mod_cast attach_pos b h j
  have q := Real.log_le_log (p _) ratio
  rw [Real.log_mul (by positivity) (p _).ne',Real.log_pow] at q
  have c : (((2^j-1:ℕ):ℝ))≤2^j := by exact_mod_cast Nat.sub_le (2^j) 1
  have d := mul_le_mul_of_nonneg_right c (by positivity : 0≤Real.log 3)
  change _-_≤_
  rw [←sub_div,pow_add]
  calc
    _ ≤ ((2:ℝ)^j*Real.log 3)/(2^h*2^j) := div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by field_simp;ring

private theorem block_path {h : ℕ} {t : ℕ→ℕ} {α : ℝ} (unit:α∈Set.Icc 0 1)
    (cap : ∀ j,t j≤2^(h+j)) (fr:Tendsto (fun j=>(t j:ℝ)/(2:ℝ)^(h+j)) atTop (𝓝 α)) :
    Tendsto (fun j=>slotLog (h+j) (t j)) atTop (𝓝 (fractionRate α)) := by
  let b := fun k=>if h≤k then t (k-h) else 0
  have eq (j : ℕ) : b (j+h)=t j := by simp [b]
  have good (k : ℕ) : b k≤2^k := by
    by_cases ge:h≤k
    · simpa [b,ge,show h+(k-h)=k by omega] using cap (k-h)
    · simp [b,ge]
  have bf : Tendsto (fun k=>(b k:ℝ)/(2:ℝ)^k) atTop (𝓝 α) := by
    rw [←tendsto_add_atTop_iff_nat h]
    simpa [eq,Nat.add_comm h] using fr
  have v := (yule_fraction_rate unit b good bf).comp (tendsto_add_atTop_nat h)
  simpa [Function.comp_def,eq,Nat.add_comm h] using v

noncomputable def tiltFraction (h : ℕ) (z : ℝ) := tiltMean h z/(2:ℝ)^h
noncomputable def tiltValue (h : ℕ) (z : ℝ) := (Real.log (polynomial h z)-tiltMean h z*Real.log z)/(2:ℝ)^h

/-- For every strictly positive tilt, the rate at the corresponding mean
fraction belongs to the explicitly computable attachment interval. -/
theorem tilted_rate_interval (h : ℕ) (z : ℝ) (hz:0<z) :
    tiltValue h z-cost 1 h≤fractionRate (tiltFraction h z) ∧
    fractionRate (tiltFraction h z)≤tiltValue h z-cost 0 h := by
  obtain ⟨t,cap,frac,coef⟩ := typical_sequence h z hz
  have cap' (j : ℕ) : t j≤2^(h+j) := by simpa [pow_add] using cap j
  have fr : Tendsto (fun j=>(t j:ℝ)/(2:ℝ)^(h+j)) atTop (𝓝 (tiltFraction h z)) := by
    refine (frac.div_const ((2:ℝ)^h)).congr fun j=>?_
    rw [pow_add];ring
  have val : Tendsto (fun j=>Real.log (blockCoefficient h j (t j):ℝ)/(2:ℝ)^(h+j)) atTop (𝓝 (tiltValue h z)) := by
    refine (coef.div_const ((2:ℝ)^h)).congr fun j=>?_
    rw [pow_add];ring
  have fracUnit : tiltFraction h z∈Set.Icc 0 1 := ⟨le_of_tendsto_of_tendsto' tendsto_const_nhds fr
    (fun j=>by positivity),le_of_tendsto_of_tendsto' fr tendsto_const_nhds (fun j=>by
      apply (div_le_one (by positivity)).mpr;exact_mod_cast cap' j)⟩
  have full := block_path fracUnit cap' fr
  have bound (j : ℕ) :
      Real.log (blockCoefficient h j (t j):ℝ)/(2:ℝ)^(h+j)-Real.log (attachmentProduct 1 h j:ℝ)/(2:ℝ)^(h+j)≤slotLog (h+j) (t j) ∧
      slotLog (h+j) (t j)≤Real.log (blockCoefficient h j (t j):ℝ)/(2:ℝ)^(h+j)-Real.log (attachmentProduct 0 h j:ℝ)/(2:ℝ)^(h+j) := by
    obtain ⟨lo,up⟩ := finite_block_bounds h j (t j)
    have l : (attachmentProduct 0 h j:ℝ)*(Z (h+j) (t j):ℝ)≤(blockCoefficient h j (t j):ℝ) := by exact_mod_cast lo
    have u : (blockCoefficient h j (t j):ℝ)≤(attachmentProduct 1 h j:ℝ)*(Z (h+j) (t j):ℝ) := by exact_mod_cast up
    have p (b) : 0<(attachmentProduct b h j:ℝ) := by exact_mod_cast attach_pos b h j
    have zz : 0<(Z (h+j) (t j):ℝ) := by exact_mod_cast Z_pos (cap' j)
    have a := Real.log_le_log (mul_pos (p _) zz) l
    have b := Real.log_le_log ((mul_pos (p _) zz).trans_le l) u
    rw [Real.log_mul (p _).ne' zz.ne'] at a b
    unfold slotLog;rw [←sub_div,←sub_div]
    exact ⟨div_le_div_of_nonneg_right (by linarith) (by positivity),div_le_div_of_nonneg_right (by linarith) (by positivity)⟩
  exact ⟨le_of_tendsto_of_tendsto' (val.sub (cost_limit 1 h)) full (fun j=>(bound j).1),
    le_of_tendsto_of_tendsto' full (val.sub (cost_limit 0 h)) (fun j=>(bound j).2)⟩


/-- A positive tilt realizing every interior mean. Compactifying the tilt by
z=y/(1-y) makes the existence equation a polynomial on [0,1]. -/
theorem tilt_exists (h : ℕ) {α : ℝ} (ha:0<α) (hb:α<1) :
    ∃ z:ℝ,0<z ∧ tiltFraction h z=α := by
  let L := 2^h
  have lp : (0:ℝ)<L := by dsimp [L];positivity
  let f := fun y : ℝ=>∑ i∈range (L+1),(Z h i:ℝ)*((i:ℝ)-α*L)*y^i*(1-y)^(L-i)
  have cont : Continuous f := by unfold f;fun_prop
  have left : f 0<0 := by
    unfold f
    rw [sum_eq_single 0]
    · have zp : (0:ℝ)<(Z h 0:ℝ) := by exact_mod_cast Z_pos (Nat.zero_le _)
      simp;positivity
    · intro i _ ne;simp [zero_pow ne]
    · simp
  have right : 0<f 1 := by
    unfold f
    rw [sum_eq_single L]
    · have zp : (0:ℝ)<(Z h L:ℝ) := by exact_mod_cast Z_pos (k:=h) le_rfl
      have mp := mul_lt_mul_of_pos_right hb lp
      simp; exact mul_pos zp (by linarith)
    · intro i hi ne
      have lo := mem_range.mp hi
      simp [show L-i≠0 by omega]
    · simp
  obtain ⟨y,hy,zero⟩ :=
    intermediate_value_Icc (show (0:ℝ)≤1 by norm_num) cont.continuousOn ⟨left.le,right.le⟩
  have yp : 0<y := lt_of_le_of_ne hy.1 (fun e=>by subst y;linarith)
  have yq : y<1 := lt_of_le_of_ne hy.2 (fun e=>by subst y;linarith)
  let z := y/(1-y)
  have d : 0<1-y := by linarith
  have zp : 0<z := div_pos yp d
  refine ⟨z,zp,?_⟩
  have pw (i : ℕ) (hi:i∈range (L+1)) : y^i*(1-y)^(L-i)=(1-y)^L*z^i := by
    dsimp [z];rw [div_pow]
    have ei := mem_range.mp hi
    have e : (1-y)^L=(1-y)^i*(1-y)^(L-i) := by rw [←pow_add,show i+(L-i)=L by omega]
    rw [e];field_simp;ring
  have sum0 : ∑ i∈range (L+1),(Z h i:ℝ)*z^i*((i:ℝ)-α*L)=0 := by
    apply (mul_eq_zero.mp (b:=_) (show (1-y)^L*(∑ i∈range (L+1),(Z h i:ℝ)*z^i*((i:ℝ)-α*L))=0 from ?_)).resolve_left (pow_ne_zero _ d.ne')
    rw [mul_sum,←zero]
    apply sum_congr rfl
    intro i hi
    rw [show (Z h i:ℝ)*((i:ℝ)-α*L)*y^i*(1-y)^(L-i)=(Z h i:ℝ)*((i:ℝ)-α*L)*(y^i*(1-y)^(L-i)) by ring,pw i hi];ring
  have den := poly_pos (h:=h) zp
  unfold tiltFraction tiltMean integral tilt
  rw [←show (L:ℝ)=(2:ℝ)^h by simp [L]]
  change (∑ i∈range (L+1),((Z h i:ℝ)*z^i/polynomial h z)*i)/(L:ℝ)=α
  rw [div_eq_iff lp.ne']
  simp_rw [div_mul_eq_mul_div,←sum_div]
  rw [div_eq_iff den.ne']
  unfold polynomial
  simp only [mul_sub,sum_sub_distrib,←sum_mul] at sum0
  linarith

def feasible (h : ℕ) (α : ℝ) (p : ℕ→ℝ) : Prop :=
  (∀ i≤2^h,0≤p i) ∧ (∑ i∈range (2^h+1),p i)=1 ∧
  (∑ i∈range (2^h+1), p i*i)=α*(2:ℝ)^h

noncomputable def entropyValue (h : ℕ) (p : ℕ→ℝ) :=
  (∑ i∈range (2^h+1),p i*Real.log ((Z h i:ℝ)/p i))/(2:ℝ)^h

private theorem tilted_feasible (h : ℕ) {z : ℝ} (hz:0<z) : feasible h (tiltFraction h z) (tilt h z) := by
  have m := tilt_mass (h:=h) hz
  refine ⟨fun i _=>tilt_nonneg h hz i,by simpa [integral] using m,?_⟩
  change tiltMean h z=tiltMean h z/(2:ℝ)^h *2^h
  field_simp

private theorem tilt_log {h i : ℕ} {z : ℝ} (hz:0<z) (hi:i≤2^h) :
    Real.log (tilt h z i)=Real.log (Z h i:ℝ)+i*Real.log z-Real.log (polynomial h z) := by
  have zi : (0:ℝ)<(Z h i:ℝ) := by exact_mod_cast Z_pos hi
  unfold tilt
  rw [Real.log_div (mul_ne_zero zi.ne' (pow_ne_zero _ hz.ne')) (poly_pos hz).ne',Real.log_mul zi.ne' (pow_ne_zero _ hz.ne'),Real.log_pow]

private theorem tilt_argmax (h : ℕ) {z : ℝ} (hz:0<z) :
    IsGreatest {v : ℝ| ∃ p,feasible h (tiltFraction h z) p ∧ entropyValue h p=v} (tiltValue h z) := by
  let F := polynomial h z
  let a := tiltFraction h z
  let P := tilt h z
  have feas := tilted_feasible h hz
  have mean (p : ℕ→ℝ) (ok : feasible h a p) :
      (∑ i∈range (2^h+1), p i*(Real.log F-i*Real.log z)) = Real.log F-tiltMean h z*Real.log z := by
    obtain ⟨_,mass,m⟩ := ok
    have eq : a*(2:ℝ)^h=tiltMean h z := by dsimp [a,tiltFraction];field_simp
    simp_rw [mul_sub,←mul_assoc (p _) _ (Real.log z),sum_sub_distrib,←sum_mul,mass,m,eq,one_mul]
  have Ppos (i : ℕ) (hi:i∈range (2^h+1)) : 0<P i := by
    have zi : (0:ℝ)<(Z h i:ℝ) := by exact_mod_cast Z_pos (Nat.le_of_lt_succ (mem_range.mp hi))
    exact div_pos (mul_pos zi (pow_pos hz _)) (poly_pos hz)
  constructor
  · refine ⟨P,feas,?_⟩
    unfold entropyValue tiltValue
    rw [←mean P feas]
    congr 1
    apply sum_congr rfl
    intro i hi
    have lower := Nat.le_of_lt_succ (mem_range.mp hi)
    have zi : (0:ℝ)<(Z h i:ℝ) := by exact_mod_cast Z_pos lower
    rw [Real.log_div zi.ne' (Ppos i hi).ne']
    change P i*(Real.log (Z h i:ℝ)-Real.log (tilt h z i))=_
    rw [tilt_log hz lower];dsimp [F];ring
  · rintro _ ⟨p,ok,rfl⟩
    apply div_le_div_of_nonneg_right _ (by positivity : 0≤(2:ℝ)^h)
    change _ ≤ Real.log F-tiltMean h z*Real.log z
    rw [←mean p ok]
    have point (i : ℕ) (hi:i∈range (2^h+1)) :
        p i*Real.log ((Z h i:ℝ)/p i)≤p i*(Real.log F-i*Real.log z)+(P i-p i) := by
      have lower := Nat.le_of_lt_succ (mem_range.mp hi)
      have non := ok.1 i lower
      rcases non.eq_or_lt with e|pi
      · rw [←e];simp [(Ppos i hi).le]
      · have zi : (0:ℝ)<(Z h i:ℝ) := by exact_mod_cast Z_pos lower
        have kl := Real.log_le_sub_one_of_pos (div_pos (Ppos i hi) pi)
        rw [Real.log_div (Ppos i hi).ne' pi.ne'] at kl
        have v := mul_le_mul_of_nonneg_left kl pi.le
        have id : p i*(P i/p i-1)=P i-p i := by rw [mul_sub,mul_div_cancel₀ _ pi.ne',mul_one]
        rw [id] at v
        change _*(Real.log (tilt h z i)-_)≤_ at v
        rw [tilt_log hz lower] at v
        rw [Real.log_div zi.ne' pi.ne'];dsimp [F];linarith
    have b := sum_le_sum point
    rw [sum_add_distrib,sum_sub_distrib,ok.2.1,feas.2.1,sub_self,add_zero] at b
    exact b

/-- The entropy-maximizing value brackets the Yule rate, with the two
explicit geometric-series corrections, at every interior position. -/
theorem interior_variational_interval (h : ℕ) {α : ℝ} (ha:0<α) (hb:α<1) :
    ∃ s:ℝ, IsGreatest {v : ℝ | ∃ p, feasible h α p ∧ entropyValue h p=v} s ∧
      s-cost 1 h≤fractionRate α ∧ fractionRate α≤s-cost 0 h := by
  obtain ⟨z,zp,mean⟩ := tilt_exists h ha hb
  subst α
  exact ⟨tiltValue h z,tilt_argmax h zp,tilted_rate_interval h z zp⟩


private theorem end_coeff (h j : ℕ) :
    blockCoefficient h j 0=Z h 0^(2^j) ∧
    blockCoefficient h j (2^(h+j))=Z h (2^h)^(2^j) := by
  induction j with
  | zero => simp [blockCoefficient]
  | succ j ih =>
    let L := 2^(h+j)
    have pw : 2^(h+(j+1))=L+L := by dsimp [L];rw [←Nat.add_assoc,pow_succ,Nat.mul_two]
    constructor
    · simp [blockCoefficient,convolution,ih.1,pow_succ (2:ℕ),pow_mul,pow_two]
    · rw [pw,blockCoefficient,convolution,sum_eq_single (L,L)]
      · change blockCoefficient h j (2^(h+j))*blockCoefficient h j (2^(h+j))=_
        rw [ih.2,pow_succ (2:ℕ),pow_mul,pow_two]
      · intro a hA ne
        have sz := mem_antidiagonal.mp hA
        have big : L<a.1 ∨ L<a.2 := by
          by_contra! b;exact ne (Prod.ext (by omega) (by omega))
        rcases big with b|b <;> simp [coef_outside h j _ b]
      · simp

private theorem endpoint_entropy (h t : ℕ) (endp:t=0 ∨ t=2^h) :
    IsGreatest {v : ℝ | ∃ p,feasible h ((t:ℝ)/2^h) p ∧ entropyValue h p=v}
      (Real.log (Z h t:ℝ)/(2:ℝ)^h) := by
  let L := 2^h
  have mt : t∈range (L+1) := by rcases endp with rfl|rfl <;> simp [L]
  have cap : ((t:ℝ)/(2:ℝ)^h)*(2:ℝ)^h=t := by field_simp
  let pt := fun i : ℕ=>if i=t then (1:ℝ) else 0
  have admiss : feasible h ((t:ℝ)/2^h) pt := by
    refine ⟨fun i _=>by dsimp [pt];split <;>norm_num,?_,?_⟩
    · change (∑ i∈range (L+1),if i=t then (1:ℝ) else 0)=1
      simp [mt]
    · rw [cap];simp [pt,ite_mul,mt,L]
  have pin (p : ℕ→ℝ) (ok : feasible h ((t:ℝ)/2^h) p) :
      ∀ i∈range (L+1),p i=pt i := by
    obtain ⟨pos,total,mean⟩ := ok
    rw [cap] at mean
    change (∑ i∈range (L+1),p i*i)=t at mean
    change (∑ i∈range (L+1),p i)=1 at total
    have split (i : ℕ) (hi : i∈range (L+1)) (ne:i≠t) : p i=0 := by
      have nn := pos i (Nat.le_of_lt_succ (mem_range.mp hi))
      rcases endp with e|e
      · subst t
        have b : p i*i≤(0:ℝ) := by
          rw [←Nat.cast_zero,←mean]
          exact single_le_sum (fun j hj=>mul_nonneg (pos _ (Nat.le_of_lt_succ (mem_range.mp hj))) (by positivity)) hi
        exact (mul_eq_zero.mp (le_antisymm b (mul_nonneg nn (by positivity)))).resolve_right (by exact_mod_cast ne)
      · have sum : ∑ j∈range (L+1),p j*((L:ℝ)-j)=0 := by
          simp only [mul_sub,sum_sub_distrib,←sum_mul,total,mean,e,one_mul];simp [L]
        have b : p i*((L:ℝ)-i)≤0 := by
          rw [←sum]
          exact single_le_sum (fun j hj=>mul_nonneg (pos _ (Nat.le_of_lt_succ (mem_range.mp hj)))
            (sub_nonneg.mpr (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj)))) hi
        have less : i<L := by have := mem_range.mp hi; change t=L at e;omega
        have d : (0:ℝ)<(L:ℝ)-i := sub_pos.mpr (by exact_mod_cast less)
        exact (mul_eq_zero.mp (le_antisymm b (mul_nonneg nn d.le))).resolve_right d.ne'
    have eq : p t=1 := by rwa [sum_eq_single t (fun i hi ne=>split i hi ne) (by simp [mt])] at total
    intro i hi
    by_cases ne:i=t
    · simp [pt,ne,eq]
    · simp [pt,ne,split i hi ne]
  have value (p : ℕ→ℝ) (ok : feasible h ((t:ℝ)/2^h) p) : entropyValue h p=Real.log (Z h t:ℝ)/(2:ℝ)^h := by
    unfold entropyValue
    congr 1
    rw [sum_eq_single t]
    · rw [pin p ok _ mt];simp [pt]
    · intro i hi ne;rw [pin p ok i hi];simp [pt,ne]
    · simp [mt,L]
  exact ⟨⟨pt,admiss,value pt admiss⟩,fun v ⟨p,ok,e⟩=>le_of_eq (e.symm.trans (value p ok))⟩

private theorem endpoint_interval (h t : ℕ) (endp:t=0 ∨ t=2^h) :
    let val:=Real.log (Z h t:ℝ)/(2:ℝ)^h
    val-cost 1 h≤fractionRate ((t:ℝ)/2^h) ∧ fractionRate ((t:ℝ)/2^h)≤val-cost 0 h := by
  let v := Real.log (Z h t:ℝ)/(2:ℝ)^h
  let seq := fun j:ℕ=>t*2^j
  have cap (j : ℕ) : seq j≤2^(h+j) := by
    dsimp [seq]; rw [pow_add];exact Nat.mul_le_mul_right _ (by rcases endp with rfl|rfl;exact Nat.zero_le _;exact le_rfl)
  have fr : Tendsto (fun j=>(seq j:ℝ)/(2:ℝ)^(h+j)) atTop (𝓝 ((t:ℝ)/2^h)) := by
    refine tendsto_const_nhds.congr fun j=>?_
    dsimp [seq];push_cast;rw [pow_add];field_simp;ring
  have unit : (t:ℝ)/(2:ℝ)^h∈Set.Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one (by positivity)).mpr (by
    exact_mod_cast (show t≤2^h by rcases endp with rfl|rfl;exact Nat.zero_le _;exact le_rfl))⟩
  have full := block_path unit cap fr
  have coef (j : ℕ) : blockCoefficient h j (seq j)=(Z h t)^(2^j) := by
    rcases endp with rfl|rfl
    · simpa [seq] using (end_coeff h j).1
    · simpa [seq,pow_add] using (end_coeff h j).2
  have zpos : (0:ℝ)<(Z h t:ℝ) := by exact_mod_cast (Z_pos (show t≤2^h by rcases endp with rfl|rfl;exact Nat.zero_le _;exact le_rfl))
  have c (j : ℕ) : Real.log (blockCoefficient h j (seq j):ℝ)/(2:ℝ)^(h+j)=v := by
    rw [coef];push_cast;rw [Real.log_pow,pow_add];push_cast;dsimp [v];field_simp;ring
  have bd (j : ℕ) :
      v-Real.log (attachmentProduct 1 h j:ℝ)/(2:ℝ)^(h+j)≤slotLog (h+j) (seq j) ∧
      slotLog (h+j) (seq j)≤v-Real.log (attachmentProduct 0 h j:ℝ)/(2:ℝ)^(h+j) := by
    obtain ⟨lo,up⟩ := finite_block_bounds h j (seq j)
    have l : (attachmentProduct 0 h j:ℝ)*(Z (h+j) (seq j):ℝ)≤(blockCoefficient h j (seq j):ℝ) := by exact_mod_cast lo
    have u : (blockCoefficient h j (seq j):ℝ)≤(attachmentProduct 1 h j:ℝ)*(Z (h+j) (seq j):ℝ) := by exact_mod_cast up
    have p (b) : 0<(attachmentProduct b h j:ℝ) := by exact_mod_cast attach_pos b h j
    have zz : 0<(Z (h+j) (seq j):ℝ) := by exact_mod_cast Z_pos (cap j)
    have a := Real.log_le_log (mul_pos (p _) zz) l
    have b := Real.log_le_log ((mul_pos (p _) zz).trans_le l) u
    rw [Real.log_mul (p _).ne' zz.ne'] at a b
    rw [←c j]
    unfold slotLog;rw [←sub_div,←sub_div]
    exact ⟨div_le_div_of_nonneg_right (by linarith) (by positivity),div_le_div_of_nonneg_right (by linarith) (by positivity)⟩
  exact ⟨le_of_tendsto_of_tendsto' ((tendsto_const_nhds (x:=v)).sub (cost_limit 1 h)) full (fun j=>(bd j).1),
    le_of_tendsto_of_tendsto' full ((tendsto_const_nhds (x:=v)).sub (cost_limit 0 h)) (fun j=>(bd j).2)⟩

/-- Inclusive endpoint version of the entropy variational bracket in the paper. -/
theorem variational_interval (h : ℕ) {α : ℝ} (unit:α∈Set.Icc 0 1) :
    ∃ s:ℝ, IsGreatest {v : ℝ | ∃ p,feasible h α p ∧ entropyValue h p=v} s ∧
      s-cost 1 h≤fractionRate α ∧ fractionRate α≤s-cost 0 h := by
  rcases unit.1.eq_or_lt with ha|ha
  · subst α
    refine ⟨Real.log (Z h 0:ℝ)/(2:ℝ)^h,?_,?_⟩
    · simpa using endpoint_entropy h 0 (Or.inl rfl)
    · simpa using endpoint_interval h 0 (Or.inl rfl)
  rcases unit.2.eq_or_lt with hb|hb
  · subst α
    have frac : ((2^h:ℕ):ℝ)/(2:ℝ)^h=1 := by push_cast;field_simp
    have e := endpoint_entropy h (2^h) (Or.inr rfl)
    have v := endpoint_interval h (2^h) (Or.inr rfl)
    rw [frac] at e v;exact ⟨_,e,v⟩
  exact interior_variational_interval h ha hb


private theorem coef_nonnegative (h j t : ℕ) : 0≤blockCoefficient h j t := by
  exact le_trans (mul_nonneg (attach_pos 0 h j).le (Z_nonneg ..)) (finite_block_bounds h j t).1

private theorem coef_positive (h j t : ℕ) (cap:t≤2^(h+j)) : 0<blockCoefficient h j t := by
  exact lt_of_lt_of_le (mul_pos (attach_pos 0 h j) (Z_pos cap)) (finite_block_bounds h j t).1

private theorem coef_adj (h j t : ℕ) :
    (1/4:ℚ)*((2:ℚ)^(h+j)-t)*blockCoefficient h j t≤(t+1:ℚ)*blockCoefficient h j (t+1) ∧
    (t+1:ℚ)*blockCoefficient h j (t+1)≤((2:ℚ)^(h+j)-t)*blockCoefficient h j t := by
  induction j generalizing t with
  | zero =>
    simp only [Nat.add_zero,blockCoefficient]
    have b := adjacent_bounds h t
    by_cases cap:t≤2^h
    · have r : (0:ℚ)≤2^h-t := by exact sub_nonneg.mpr (by exact_mod_cast cap)
      have v := mul_le_mul_of_nonneg_right (ratio_quarter h) (mul_nonneg r (Z_nonneg h t))
      exact ⟨by linarith [b.1],b.2⟩
    · rw [Z_outside (k:=h) (t:=t) (by omega),Z_outside (k:=h) (t:=t+1) (by omega)];simp
  | succ j ih =>
    simp only [blockCoefficient,conv_step]
    unfold convolution
    rw [mul_sum,mul_sum]
    have term (i : ℕ×ℕ) (hi:i∈antidiagonal t) :
        (1/4:ℚ)*((2:ℚ)^(h+(j+1))-t)*(blockCoefficient h j i.1*blockCoefficient h j i.2) ≤
          ((i.1+1:ℚ)*blockCoefficient h j (i.1+1))*blockCoefficient h j i.2+
            blockCoefficient h j i.1*((i.2+1:ℚ)*blockCoefficient h j (i.2+1)) ∧
        ((i.1+1:ℚ)*blockCoefficient h j (i.1+1))*blockCoefficient h j i.2+
            blockCoefficient h j i.1*((i.2+1:ℚ)*blockCoefficient h j (i.2+1)) ≤
          ((2:ℚ)^(h+(j+1))-t)*(blockCoefficient h j i.1*blockCoefficient h j i.2) := by
      have L := mul_le_mul_of_nonneg_right (ih i.1).1 (coef_nonnegative h j i.2)
      have U := mul_le_mul_of_nonneg_right (ih i.1).2 (coef_nonnegative h j i.2)
      have r := mul_le_mul_of_nonneg_left (ih i.2).1 (coef_nonnegative h j i.1)
      have s := mul_le_mul_of_nonneg_left (ih i.2).2 (coef_nonnegative h j i.1)
      have eq : (i.1:ℚ)+i.2=t := by exact_mod_cast mem_antidiagonal.mp hi
      rw [←eq,←Nat.add_assoc,pow_succ];constructor <;>linarith
    exact ⟨sum_le_sum fun i hi=>(term i hi).1,sum_le_sum fun i hi=>(term i hi).2⟩

private def avgCoef (h j t : ℕ) := blockCoefficient h j t/((2^(h+j)).choose t:ℚ)

private theorem avgCoef_pos (h j t : ℕ) (cap:t≤2^(h+j)) : 0<avgCoef h j t :=
  div_pos (coef_positive h j t cap) (by exact_mod_cast Nat.choose_pos cap)

private theorem avgCoef_step (h j t : ℕ) (cap:t<2^(h+j)) :
    |Real.log (avgCoef h j (t+1):ℝ)-Real.log (avgCoef h j t:ℝ)|≤Real.log 4 := by
  let q := 2^(h+j)
  let W := blockCoefficient h j
  have a : (0:ℚ)<q.choose t := by exact_mod_cast Nat.choose_pos cap.le
  have b : (0:ℚ)<q.choose (t+1) := by exact_mod_cast Nat.choose_pos cap
  have fact : (q.choose (t+1):ℚ)*(t+1)=(q.choose t:ℚ)*(q-t) := by
    have v : (q.choose (t+1):ℚ)*(t+1)=(q.choose t:ℚ)*((q-t:ℕ):ℚ) := by exact_mod_cast Nat.choose_succ_right_eq q t
    rwa [Nat.cast_sub cap.le] at v
  have qeq : (q:ℚ)=2^(h+j) := by simp [q]
  obtain ⟨low,high⟩ := coef_adj h j t
  rw [←qeq] at low high
  have low' : ((q:ℚ)-t)*W t≤4*((t+1:ℚ)*W (t+1)) := by dsimp [W];linarith
  have small := mul_le_mul_of_nonneg_left low' a.le
  have large := mul_le_mul_of_nonneg_left high a.le
  have fac : (0:ℚ)<t+1 := by positivity
  have l : avgCoef h j t≤4*avgCoef h j (t+1) := by
    change W t/(q.choose t:ℚ)≤4*(W (t+1)/(q.choose (t+1):ℚ))
    rw [←mul_div_assoc,div_le_div_iff₀ a b];apply (mul_le_mul_right fac).mp
    linear_combination small+W t*fact
  have u : avgCoef h j (t+1)≤avgCoef h j t := by
    apply (div_le_div_iff₀ b a).mpr
    apply (mul_le_mul_right fac).mp
    linear_combination large-blockCoefficient h j t*fact
  have p : (0:ℝ)<(avgCoef h j t:ℝ) := by exact_mod_cast avgCoef_pos h j t cap.le
  have r : (0:ℝ)<(avgCoef h j (t+1):ℝ) := by exact_mod_cast avgCoef_pos h j (t+1) cap
  have lr := Real.log_le_log p (show (avgCoef h j t:ℝ)≤4*(avgCoef h j (t+1):ℝ) by exact_mod_cast l)
  have ur := Real.log_le_log r (show (avgCoef h j (t+1):ℝ)≤(avgCoef h j t:ℝ) by exact_mod_cast u)
  rw [Real.log_mul (by norm_num) r.ne'] at lr
  rw [abs_le];constructor <;>linarith [show 0≤Real.log 4 by positivity]

private theorem avgCoef_lipschitz {h j s t : ℕ} (hs:s≤2^(h+j)) (ht:t≤2^(h+j)) :
    |Real.log (avgCoef h j s:ℝ)-Real.log (avgCoef h j t:ℝ)|≤|(s:ℝ)-t| * Real.log 4 := by
  wlog ge:s≤t generalizing s t
  · simpa only [abs_sub_comm] using this ht hs (by omega)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ge
  have rec (d : ℕ) (hcap:s+d≤2^(h+j)) :
      |Real.log (avgCoef h j s:ℝ)-Real.log (avgCoef h j (s+d):ℝ)|≤d*Real.log 4 := by
    induction d with
    | zero => simp
    | succ d ih =>
      have inc := avgCoef_step h j (s+d) (by omega)
      rw [abs_sub_comm] at inc;rw [←Nat.add_assoc];push_cast
      exact le_trans (abs_sub_le _ (Real.log (avgCoef h j (s+d):ℝ)) _) (by linarith [ih (by omega)])
  have eq : (s:ℝ)-(s+d:ℕ)=-(d:ℝ) := by push_cast;ring
  rw [eq,abs_neg,abs_of_nonneg (by positivity : 0≤(d:ℝ))];exact rec _ ht

private theorem block_choose {h : ℕ} {t : ℕ→ℕ} {α : ℝ} (cap:∀ j,t j≤2^(h+j))
    (fr:Tendsto (fun j=>(t j:ℝ)/(2:ℝ)^(h+j)) atTop (𝓝 α)) :
    Tendsto (fun j=>chooseLog (h+j) (t j)) atTop (𝓝 (Real.binEntropy α)) := by
  let b := fun k=>if h≤k then t (k-h) else 0
  have eq (j : ℕ) : b (j+h)=t j := by simp [b]
  have good (k : ℕ) : b k≤2^k := by
    by_cases ge:h≤k
    · simpa [b,ge,show h+(k-h)=k by omega] using cap (k-h)
    · simp [b,ge]
  have bf : Tendsto (fun k=>(b k:ℝ)/(2:ℝ)^k) atTop (𝓝 α) := by
    rw [←tendsto_add_atTop_iff_nat h];simpa [eq,Nat.add_comm h] using fr
  have v := (chooseLog_limit b good α bf).comp (tendsto_add_atTop_nat h)
  simpa [Function.comp_def,eq,Nat.add_comm h] using v

noncomputable def coefficientLog (h j t : ℕ) := Real.log (blockCoefficient h j t:ℝ)/(2:ℝ)^(h+j)

private theorem coefficient_transfer {h : ℕ} {α s : ℝ} {u t : ℕ→ℕ}
    (cu:∀ j,u j≤2^(h+j)) (ct:∀ j,t j≤2^(h+j))
    (fu:Tendsto (fun j=>(u j:ℝ)/(2:ℝ)^(h+j)) atTop (𝓝 α))
    (ft:Tendsto (fun j=>(t j:ℝ)/(2:ℝ)^(h+j)) atTop (𝓝 α))
    (lim:Tendsto (fun j=>coefficientLog h j (u j)) atTop (𝓝 s)) :
    Tendsto (fun j=>coefficientLog h j (t j)) atTop (𝓝 s) := by
  let g := fun j t=>Real.log (avgCoef h j t:ℝ)/(2:ℝ)^(h+j)
  have split (j i) (cap:i≤2^(h+j)) : coefficientLog h j i=g j i+chooseLog (h+j) i := by
    dsimp [g,coefficientLog,avgCoef,chooseLog];push_cast
    have p : (0:ℝ)<(blockCoefficient h j i:ℝ) := by exact_mod_cast coef_positive h j i cap
    have c : (0:ℝ)<(2^(h+j)).choose i := by exact_mod_cast Nat.choose_pos cap
    rw [Real.log_div p.ne' c.ne'];ring
  have norm : Tendsto (fun j=>g j (t j)-g j (u j)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have z := (ft.sub fu).abs.mul_const (Real.log 4)
    simp only [sub_self,abs_zero,zero_mul] at z
    refine squeeze_zero (fun _=>norm_nonneg _) (fun j=>?_) z
    change |Real.log (avgCoef h j (t j):ℝ)/2^(h+j)-Real.log (avgCoef h j (u j):ℝ)/2^(h+j)|≤
      |(t j:ℝ)/2^(h+j)-(u j:ℝ)/2^(h+j)| *Real.log 4
    rw [←sub_div,abs_div,←sub_div,abs_div,abs_of_pos (by positivity : 0<(2:ℝ)^(h+j))]
    calc
      _ ≤ (|(t j:ℝ)-u j| *Real.log 4)/(2:ℝ)^(h+j) := div_le_div_of_nonneg_right (avgCoef_lipschitz (ct j) (cu j)) (by positivity)
      _ = _ := by ring
  have out := ((lim.sub (block_choose cu fu)).add norm).add (block_choose ct ft)
  simp only [sub_add_cancel,add_zero] at out
  refine out.congr fun j=>?_
  rw [split _ _ (cu j),split _ _ (ct j)];ring

/-- Exact coefficient variational limit for every converging sequence of
integer budgets, including both endpoints. Its value is the same maximum
that occurs in the rigorous rate interval. -/
theorem coefficient_variational_limit (h : ℕ) {α : ℝ} (unit:α∈Set.Icc 0 1)
    (t : ℕ→ℕ) (ct:∀ j,t j≤2^(h+j)) (ft:Tendsto (fun j=>(t j:ℝ)/(2:ℝ)^(h+j)) atTop (𝓝 α)) :
    ∃ s,IsGreatest {v : ℝ | ∃ p,feasible h α p ∧ entropyValue h p=v} s ∧
      Tendsto (fun j=>coefficientLog h j (t j)) atTop (𝓝 s) ∧
      s-cost 1 h≤fractionRate α ∧ fractionRate α≤s-cost 0 h := by
  obtain ⟨v,maxv,interval⟩ := variational_interval h unit
  refine ⟨v,maxv,?_,interval⟩
  by_cases interior : 0<α ∧ α<1
  · obtain ⟨z,zp,e⟩ := tilt_exists h interior.1 interior.2
    have opt := tilt_argmax h zp
    rw [e] at opt
    have id := maxv.unique opt
    obtain ⟨u,cap,fu,cu⟩ := typical_sequence h z zp
    have cap' (j) : u j≤2^(h+j) := by simpa [pow_add] using cap j
    have frac : Tendsto (fun j=>(u j:ℝ)/(2:ℝ)^(h+j)) atTop (𝓝 α) := by
      rw [←e];refine (fu.div_const ((2:ℝ)^h)).congr fun j=>?_;rw [pow_add];ring
    refine coefficient_transfer cap' ct frac ft ?_
    rw [id];refine (cu.div_const ((2:ℝ)^h)).congr fun j=>?_
    dsimp [coefficientLog];rw [pow_add];ring
  · have en : α=0 ∨ α=1 := by
      rcases unit.1.eq_or_lt with h|h
      · exact Or.inl h.symm
      rcases unit.2.eq_or_lt with e|e
      · exact Or.inr e
      exact (interior ⟨h,e⟩).elim
    have endpoint (u : ℕ) (edge : u=0 ∨ u=2^h) (e : (u:ℝ)/(2:ℝ)^h=α) :
        Tendsto (fun j=>coefficientLog h j (t j)) atTop (𝓝 v) := by
      let seq := fun j=>u*2^j
      have bound : u≤2^h := by rcases edge with rfl|rfl;exact Nat.zero_le _;exact le_rfl
      have good (j) : seq j≤2^(h+j) := by dsimp [seq];rw [pow_add];exact Nat.mul_le_mul_right _ bound
      have fr : Tendsto (fun j=>(seq j:ℝ)/(2:ℝ)^(h+j)) atTop (𝓝 α) := by
        rw [←e];refine tendsto_const_nhds.congr fun j=>?_
        dsimp [seq];push_cast;rw [pow_add];field_simp;ring
      have opt := endpoint_entropy h u edge;rw [e] at opt
      refine coefficient_transfer good ct fr ft ?_
      rw [maxv.unique opt]
      refine tendsto_const_nhds.congr fun j=>?_
      have eq : blockCoefficient h j (seq j)=Z h u^(2^j) := by
        rcases edge with rfl|rfl
        · simpa [seq] using (end_coeff h j).1
        · simpa [seq,pow_add] using (end_coeff h j).2
      dsimp [coefficientLog];rw [eq];push_cast;rw [Real.log_pow,pow_add];push_cast;field_simp;ring
    rcases en with rfl|rfl
    · exact endpoint 0 (Or.inl rfl) (by simp)
    · exact endpoint (2^h) (Or.inr rfl) (by push_cast;field_simp)

end SackinProbabilities.BlockRates
