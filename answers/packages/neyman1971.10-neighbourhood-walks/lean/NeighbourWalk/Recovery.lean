module
public import NeighbourWalk.Defs
public noncomputable section
namespace NeighbourWalk
open Set Filter
open scoped BigOperators Topology

theorem factor_at_zero (c : Coord) (hc : c.good) : c.factor 0=1 := by
  have size : (c.size:ℝ)≠0 := by have := hc.1; positivity
  simp [Coord.factor,size]

theorem factor_positive (c : Coord) (hc : c.good) (t : ℝ) : 0<c.factor t := by
  have m : (2:ℝ)≤c.size := by exact_mod_cast hc.1
  have hSize : 0 < (c.size : ℝ) := by linarith
  have hSub : 0 ≤ (c.size : ℝ)-1 := by linarith
  unfold Coord.factor
  positivity

theorem curve_cons (c : Coord) (C : List Coord) (t : ℝ) :
    curve (c::C) t=c.factor t*curve C t := by simp [curve]

theorem cancel_coordinate (c : Coord) (hc : c.good) (C D : List Coord) (t : ℝ)
    (eq : curve (c::C) t=curve (c::D) t) : curve C t=curve D t := by
  simpa only [curve_cons,mul_right_inj' (factor_positive c hc t).ne'] using eq

theorem first_zero (c : Coord) (hc : c.good) :
    c.cfactor (((Real.log ((c.size:ℝ)-1):ℝ):ℂ)/c.rate+
      (Real.pi:ℂ)*Complex.I/c.rate)=0 := by
  have k : (c.rate:ℂ)≠0 := by exact_mod_cast hc.2.ne'
  have m : (1:ℝ)<c.size := by exact_mod_cast (show 1<c.size from hc.1)
  have mp : 0<(c.size:ℝ)-1 := by linarith
  let u := (Real.log ((c.size:ℝ)-1):ℂ)
  have rewriteExp : -(c.rate:ℂ)*(u/c.rate+(Real.pi:ℂ)*Complex.I/c.rate)=
      -u+(-((Real.pi:ℂ)*Complex.I)) := by field_simp [k]; ring
  unfold Coord.cfactor
  rw [rewriteExp,Complex.exp_add,Complex.exp_neg,Complex.exp_neg,Complex.exp_pi_mul_I]
  have eu : Complex.exp u=(c.size:ℂ)-1 := by
    change Complex.exp (((Real.log ((c.size:ℝ)-1)):ℝ):ℂ)=_
    rw [←Complex.ofReal_exp,Real.exp_log mp]; norm_cast
  rw [eu]
  have z : (c.size:ℂ)-1≠0 := by exact_mod_cast mp.ne'
  field_simp [z]; ring

private def complexCurve (C : List Coord) (z : ℂ) : ℂ :=
  (C.map (fun c => c.cfactor z)).prod

private theorem complexCurve_real (C : List Coord) (t : ℝ) :
    complexCurve C t = (curve C t : ℂ) := by
  induction C with
  | nil => simp [complexCurve, curve]
  | cons c C ih =>
    simp only [complexCurve, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih, curve_cons, Complex.ofReal_mul]
    congr 1
    unfold Coord.factor Coord.cfactor
    push_cast
    rfl

private theorem complexCurve_analytic (C : List Coord) (z : ℂ) :
    AnalyticAt ℂ (complexCurve C) z := by
  induction C with
  | nil =>
    change AnalyticAt ℂ (fun _ => (1 : ℂ)) z
    exact analyticAt_const
  | cons c C ih =>
    have h : AnalyticAt ℂ c.cfactor z := by
      unfold Coord.cfactor
      fun_prop
    exact h.fun_mul ih

private theorem complexCurve_ext (C D : List Coord)
    (same : ∀ t : ℝ, 0 < t → curve C t = curve D t) :
    complexCurve C = complexCurve D := by
  have tt : Tendsto Complex.ofReal (𝓝[>] (1:ℝ)) (𝓝[≠] (1:ℂ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact (Complex.continuous_ofReal.tendsto (1:ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (a := (1:ℝ)) (s := Ioi 1)] with t ht
      have ht' : (1:ℝ) < t := ht
      have ne : (t:ℂ) ≠ (1:ℂ) := by exact_mod_cast ht'.ne'
      exact ne
  have frequent : ∃ᶠ t : ℝ in 𝓝[>] (1:ℝ), complexCurve C t = complexCurve D t := by
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin (a := (1:ℝ)) (s := Ioi 1)] with t ht
    have ht' : (1:ℝ) < t := ht
    rw [complexCurve_real, complexCurve_real, same t (by linarith)]
  exact AnalyticOnNhd.eq_of_frequently_eq (fun z _ => complexCurve_analytic C z)
    (fun z _ => complexCurve_analytic D z) (tt.frequently frequent)

private def firstZero (c : Coord) : ℂ :=
  (Real.log ((c.size:ℝ)-1) : ℂ) / c.rate + (Real.pi:ℂ)*Complex.I / c.rate

private theorem firstZero_maximal (c d : Coord) (hc : c.good) (hd : d.good)
    (hle : d.rate ≤ c.rate) (zero : d.cfactor (firstZero c) = 0) : d = c := by
  have dSize : 0 < (d.size:ℝ)-1 := by
    have hm : (2:ℝ) ≤ d.size := by exact_mod_cast hd.1
    linarith
  have cSize : 0 < (c.size:ℝ)-1 := by
    have hm : (2:ℝ) ≤ c.size := by exact_mod_cast hc.1
    linarith
  have ds : (d.size:ℂ)-1 ≠ 0 := by exact_mod_cast dSize.ne'
  have dm : (d.size:ℂ) ≠ 0 := by
    have : (d.size:ℝ) ≠ 0 := by linarith
    exact_mod_cast this
  have zd : d.cfactor (firstZero d) = 0 := first_zero d hd
  unfold Coord.cfactor at zero zd
  have h₁ := (div_eq_zero_iff.mp zero).resolve_right dm
  have h₂ := (div_eq_zero_iff.mp zd).resolve_right dm
  have eqExp :
      Complex.exp (-(d.rate:ℂ)*firstZero c) = Complex.exp (-(d.rate:ℂ)*firstZero d) := by
    apply (mul_right_inj' ds).mp
    linear_combination h₁ - h₂
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp eqExp
  have im (e : Coord) : (firstZero e).im = Real.pi/e.rate := by
    simp [firstZero, Complex.add_im, Complex.div_ofReal_im, Complex.mul_im]
  have re (e : Coord) : (firstZero e).re = Real.log ((e.size:ℝ)-1)/e.rate := by
    simp [firstZero, Complex.add_re, Complex.div_ofReal_re, Complex.mul_re]
  have him := congrArg Complex.im hn
  simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.neg_im, Complex.neg_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_im, Complex.I_re, Complex.intCast_im,
    Complex.intCast_re, zero_mul, mul_zero,
    zero_add, add_zero, sub_zero, neg_zero, mul_one, im] at him
  norm_num at him
  have hcpi : 0 < Real.pi / c.rate := div_pos Real.pi_pos hc.2
  have hdpi : 0 < Real.pi / d.rate := div_pos Real.pi_pos hd.2
  have hdc : d.rate * (Real.pi / c.rate) ≤ Real.pi := by
    calc
      _ ≤ c.rate * (Real.pi / c.rate) := mul_le_mul_of_nonneg_right hle hcpi.le
      _ = _ := by field_simp [hc.2.ne']
  have hdd : d.rate * (Real.pi / d.rate) = Real.pi := by field_simp [hd.2.ne']
  have hlow : 0 ≤ (n:ℝ) := by
    by_contra! h
    have := mul_neg_of_neg_of_pos h (show 0 < 2*Real.pi by positivity)
    nlinarith
  have hhigh : (n:ℝ) < 1 := by
    by_contra! h
    have := mul_le_mul_of_nonneg_right h (show 0 ≤ 2*Real.pi by positivity)
    nlinarith [mul_pos hd.2 hcpi, Real.pi_pos]
  have hn0 : n = 0 := by
    have n0 : 0 ≤ n := by exact_mod_cast hlow
    have n1 : n < 1 := by exact_mod_cast hhigh
    omega
  subst n
  have eqRate : d.rate = c.rate := by
    have h := him
    simp at h
    have hex := (div_mul_cancel₀ Real.pi hc.2.ne').symm
    nlinarith
  have hre := congrArg Complex.re hn
  simp only [Int.cast_zero, zero_mul, add_zero, Complex.mul_re, Complex.neg_re,
    Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, neg_zero, re] at hre
  have eqLog : Real.log ((c.size:ℝ)-1) = Real.log ((d.size:ℝ)-1) := by
    rw [eqRate] at hre
    have cNonzero := hc.2.ne'
    field_simp [cNonzero] at hre
    nlinarith
  have eqSize := (Real.log_injOn_pos cSize dSize) eqLog
  have eqSize' : c.size = d.size := by
    have : (c.size:ℝ) = (d.size:ℝ) := by linarith
    exact_mod_cast this
  cases c
  cases d
  congr
  · exact eqSize'.symm

private theorem curve_perm {C D : List Coord} (h : C.Perm D) (t : ℝ) :
    curve C t = curve D t := by
  unfold curve
  exact (h.map (fun c => c.factor t)).prod_eq

theorem curve_identifies (C D : List Coord) (hc : ∀ c∈C,c.good) (hd : ∀ d∈D,d.good)
    (same : ∀ t : ℝ,0<t → curve C t=curve D t) : C.Perm D := by
  classical
  generalize hN : C.length = N
  induction N using Nat.strong_induction_on generalizing C D with
  | ind N ih =>
    by_cases hnil : C = [] ∧ D = []
    · simp [hnil.1, hnil.2]
    have hn : (C ++ D).toFinset.Nonempty := by
      by_contra! h
      apply hnil
      have empty : C ++ D = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro e he
        have : e ∈ (C ++ D).toFinset := List.mem_toFinset.mpr he
        simp [h] at this
      exact List.append_eq_nil_iff.mp empty
    obtain ⟨c, cm, cMax⟩ := Finset.exists_max_image (C ++ D).toFinset Coord.rate hn
    have cm' := List.mem_append.mp (List.mem_toFinset.mp cm)
    have gc := cm'.elim (hc c) (hd c)
    have zeros (E : List Coord) (hmem : c ∈ E) : complexCurve E (firstZero c) = 0 :=
      List.prod_eq_zero (List.mem_map.mpr ⟨c, hmem, first_zero c gc⟩)
    have pick (E : List Coord) (hgood : ∀ e∈E, e.good)
        (hSub : ∀ e∈E, e ∈ C ++ D) (hz : complexCurve E (firstZero c) = 0) : c ∈ E := by
      obtain ⟨d, hdE, hf⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp hz)
      have dc := firstZero_maximal c d gc (hgood d hdE)
        (cMax d (List.mem_toFinset.mpr (hSub d hdE))) hf
      simpa [dc] using hdE
    have cont := complexCurve_ext C D same
    obtain ⟨cC, cD⟩ : c ∈ C ∧ c ∈ D := by
      rcases cm' with h | h
      · exact ⟨h, pick D hd (fun e he => List.mem_append_right C he) (cont ▸ zeros C h)⟩
      · exact ⟨pick C hc (fun e he => List.mem_append_left D he) (cont.symm ▸ zeros D h), h⟩
    have pC := List.perm_cons_erase cC
    have pD := List.perm_cons_erase cD
    have short : (C.erase c).length < N := by
      rw [← hN, List.length_erase_of_mem cC]
      have := List.length_pos_of_mem cC
      omega
    have tails := ih _ short (C.erase c) (D.erase c)
      (fun e he => hc e (List.mem_of_mem_erase he))
      (fun e he => hd e (List.mem_of_mem_erase he))
      (fun t ht => cancel_coordinate c gc _ _ t
        ((curve_perm pC t).symm.trans ((same t ht).trans (curve_perm pD t)))) rfl
    exact pC.trans ((tails.cons c).trans pD.symm)

section Moments

open Polynomial

private def allSubsets (C : List Coord) : Finset (Finset (Fin C.length)) :=
  (Finset.univ : Finset (Fin C.length)).powerset

private def subsetRate (C : List Coord) (I : Finset (Fin C.length)) : ℝ :=
  ∑ i ∈ I, (C.get i).rate

private def subsetWeight (C : List Coord) (I : Finset (Fin C.length)) : ℝ :=
  (∏ i ∈ I, ((C.get i).size-1:ℝ) * ((C.get i).size:ℝ)⁻¹) *
    ∏ i ∈ Finset.univ \ I, ((C.get i).size:ℝ)⁻¹

private def rateWeight (C : List Coord) (a : ℝ) : ℝ :=
  ∑ I ∈ (allSubsets C).filter (fun I => subsetRate C I = a), subsetWeight C I

private theorem subsetWeight_pos (C : List Coord) (hc : ∀ c∈C,c.good)
    (I : Finset (Fin C.length)) : 0 < subsetWeight C I := by
  have hs (i : Fin C.length) : (2:ℝ) ≤ (C.get i).size := by
    exact_mod_cast (hc _ (List.get_mem C i)).1
  have hpos (i : Fin C.length) : (0:ℝ) < (C.get i).size := by linarith [hs i]
  have hsub (i : Fin C.length) : 0 < ((C.get i).size:ℝ)-1 := by linarith [hs i]
  exact mul_pos
    (Finset.prod_pos fun i _ => mul_pos (hsub i) (inv_pos.mpr (hpos i)))
    (Finset.prod_pos fun i _ => inv_pos.mpr (hpos i))

private theorem rateWeight_pos (C : List Coord) (hc : ∀ c∈C,c.good)
    {a : ℝ} (ha : a ∈ subsetRates C) : 0 < rateWeight C a := by
  change a ∈ (allSubsets C).image (subsetRate C) at ha
  obtain ⟨I, hI, eq⟩ := Finset.mem_image.mp ha
  exact Finset.sum_pos' (fun J _ => (subsetWeight_pos C hc J).le)
    ⟨I, Finset.mem_filter.mpr ⟨hI, eq⟩, subsetWeight_pos C hc I⟩

private theorem curve_expansion (C : List Coord) (t : ℝ) :
    curve C t = ∑ a ∈ subsetRates C, rateWeight C a * Real.exp (-a*t) := by
  have prodForm : curve C t = ∏ i, (C.get i).factor t := by
    unfold curve
    rw [← List.prod_ofFn]
    exact congrArg List.prod (List.ofFn_getElem_eq_map C (fun c => c.factor t)).symm
  have distribute (i : Fin C.length) :
      (C.get i).factor t =
        ((C.get i).size-1:ℝ) * Real.exp (-(C.get i).rate*t) *
          ((C.get i).size:ℝ)⁻¹ + ((C.get i).size:ℝ)⁻¹ := by
    unfold Coord.factor
    rw [div_eq_mul_inv]
    ring
  rw [prodForm]
  simp_rw [distribute]
  rw [Finset.prod_add]
  have term (I : Finset (Fin C.length)) :
      ((∏ i ∈ I, ((C.get i).size-1:ℝ) * Real.exp (-(C.get i).rate*t) *
          ((C.get i).size:ℝ)⁻¹) * ∏ i ∈ Finset.univ \ I, ((C.get i).size:ℝ)⁻¹) =
        subsetWeight C I * Real.exp (-subsetRate C I*t) := by
    unfold subsetWeight subsetRate
    simp_rw [show ∀ i : Fin C.length,
      ((C.get i).size-1:ℝ) * Real.exp (-(C.get i).rate*t) * ((C.get i).size:ℝ)⁻¹ =
        (((C.get i).size-1:ℝ) * ((C.get i).size:ℝ)⁻¹) * Real.exp (-(C.get i).rate*t)
      by intro i; ring]
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.sum_mul, Finset.sum_neg_distrib]
    ring
  simp_rw [term]
  change (∑ I ∈ allSubsets C, subsetWeight C I * Real.exp (-subsetRate C I*t)) = _
  unfold rateWeight
  simp_rw [Finset.sum_mul]
  symm
  calc
    _ = ∑ a ∈ subsetRates C, ∑ I ∈ (allSubsets C).filter (fun I => subsetRate C I = a),
          subsetWeight C I * Real.exp (-subsetRate C I*t) := by
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun I hi => by
        rw [(Finset.mem_filter.mp hi).2]
    _ = _ := Finset.sum_fiberwise_of_maps_to
      (fun I hi => Finset.mem_image_of_mem (subsetRate C) hi) _

private def sampleAtom (d a : ℝ) : ℝ := Real.exp (-a*d)

private theorem sampleAtom_injective {d : ℝ} (hd : 0 < d) :
    Function.Injective (sampleAtom d) := by
  intro a b he
  have ee := Real.exp_injective he
  change -a*d = -b*d at ee
  have ab := mul_right_cancel₀ hd.ne' (by linarith only [ee] : a*d = b*d)
  exact ab

private theorem curve_sample (C : List Coord) (d : ℝ) (n : ℕ) :
    curve C (n*d) = ∑ a ∈ subsetRates C, rateWeight C a * sampleAtom d a ^ n := by
  rw [curve_expansion]
  refine Finset.sum_congr rfl fun a _ => congrArg (rateWeight C a * ·) ?_
  rw [sampleAtom, ← Real.exp_natCast_mul]
  congr 1
  ring

private def vectorPolynomial {m : ℕ} (v : Fin m → ℝ) : Polynomial ℝ :=
  ∑ i : Fin m, Polynomial.C (v i) * Polynomial.X ^ i.val

private theorem vectorPolynomial_eval {m : ℕ} (v : Fin m → ℝ) (x : ℝ) :
    (vectorPolynomial v).eval x = ∑ i, v i * x^i.val := by
  simp [vectorPolynomial, Polynomial.eval_finsetSum]

private theorem vectorPolynomial_coeff {m : ℕ} (v : Fin m → ℝ) (i : Fin m) :
    (vectorPolynomial v).coeff i.val = v i := by
  classical
  unfold vectorPolynomial
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow, Fin.val_inj, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem vectorPolynomial_degree {m : ℕ} (hm : 0 < m) (v : Fin m → ℝ) :
    (vectorPolynomial v).natDegree < m := by
  apply Nat.lt_of_le_pred
  · omega
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  unfold vectorPolynomial
  rw [finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  have hge : m ≤ j := by
    rw [← Nat.succ_pred_eq_of_pos hm]
    exact Nat.succ_le_of_lt hj
  have hn : j ≠ i.val := ne_of_gt (i.isLt.trans_le hge)
  simp [hn]

private theorem hankel_mulVec {m : ℕ} (C : List Coord) (d : ℝ) (v : Fin m → ℝ)
    (i : Fin m) :
    (hankel (curve C) d m).mulVec v i =
      ∑ a ∈ subsetRates C, rateWeight C a * sampleAtom d a ^ i.val *
        (vectorPolynomial v).eval (sampleAtom d a) := by
  unfold Matrix.mulVec dotProduct hankel
  simp_rw [curve_sample, Finset.sum_mul, vectorPolynomial_eval, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
  rw [pow_add]
  ring

private theorem hankel_kernel {m : ℕ} (C : List Coord) (hc : ∀ c∈C,c.good)
    (d : ℝ) (v : Fin m → ℝ) :
    (hankel (curve C) d m).mulVec v = 0 ↔
      ∀ a ∈ subsetRates C, (vectorPolynomial v).eval (sampleAtom d a) = 0 := by
  constructor
  · intro he
    have hq : (∑ i, v i * (hankel (curve C) d m).mulVec v i) =
        ∑ a ∈ subsetRates C, rateWeight C a * ((vectorPolynomial v).eval (sampleAtom d a))^2 := by
      simp_rw [hankel_mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      calc
        _ = ∑ i, (rateWeight C a * (vectorPolynomial v).eval (sampleAtom d a)) *
            (v i * sampleAtom d a ^ i.val) := Finset.sum_congr rfl fun i _ => by ring
        _ = _ := by rw [← Finset.mul_sum, ← vectorPolynomial_eval]; ring
    simp [he] at hq
    have terms := (Finset.sum_eq_zero_iff_of_nonneg (f := fun a =>
      rateWeight C a * ((vectorPolynomial v).eval (sampleAtom d a))^2)
      (fun a ha => mul_nonneg (rateWeight_pos C hc ha).le (sq_nonneg _))).mp hq.symm
    intro a ha
    have hz := (mul_eq_zero.mp (terms a ha)).resolve_left (rateWeight_pos C hc ha).ne'
    simpa using hz
  · intro he
    funext i
    rw [hankel_mulVec]
    exact Finset.sum_eq_zero fun a ha => by rw [he a ha, mul_zero]

private def atomPolynomial (S : Finset ℝ) (d : ℝ) : Polynomial ℝ :=
  ∏ a ∈ S, (Polynomial.X - Polynomial.C (sampleAtom d a))

private theorem atomPolynomial_monic (S : Finset ℝ) (d : ℝ) :
    (atomPolynomial S d).Monic :=
  Polynomial.monic_prod_of_monic S _ fun _ _ => Polynomial.monic_X_sub_C _

private theorem atomPolynomial_degree (S : Finset ℝ) (d : ℝ) :
    (atomPolynomial S d).natDegree = S.card := by
  unfold atomPolynomial
  rw [Polynomial.natDegree_prod _ _ (fun _ _ => Polynomial.X_sub_C_ne_zero _)]
  simp

private theorem atomPolynomial_eval_zero (S : Finset ℝ) {d : ℝ} (hd : 0 < d) (a : ℝ) :
    (atomPolynomial S d).eval (sampleAtom d a) = 0 ↔ a ∈ S := by
  simp only [atomPolynomial, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, Finset.prod_eq_zero_iff, sub_eq_zero]
  exact ⟨fun ⟨b, hb, he⟩ => (sampleAtom_injective hd he).symm ▸ hb, fun ha => ⟨a, ha, rfl⟩⟩

private theorem vectorPolynomial_of_coeff {m : ℕ} (p : Polynomial ℝ)
    (hp : p.natDegree < m) : vectorPolynomial (fun i : Fin m => p.coeff i.val) = p := by
  unfold vectorPolynomial
  rw [Fin.sum_univ_eq_sum_range (fun j => Polynomial.C (p.coeff j) * Polynomial.X^j)]
  exact (p.as_sum_range_C_mul_X_pow' hp).symm

theorem hankel_rank (C : List Coord) (hc : ∀ c∈C,c.good) (d : ℝ) (hd : 0<d) :
    let r := (subsetRates C).card
    (∀ m : ℕ, 0 < m → m ≤ r → (hankel (curve C) d m).det ≠ 0) ∧
    (hankel (curve C) d (r+1)).det=0 := by
  let S := subsetRates C
  let r := S.card
  change (∀ m : ℕ, 0 < m → m ≤ r → (hankel (curve C) d m).det ≠ 0) ∧
    (hankel (curve C) d (r+1)).det = 0
  constructor
  · intro m hm hm'
    let M := hankel (curve C) d m
    apply IsUnit.ne_zero
    apply (Matrix.isUnit_iff_isUnit_det M).mp
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro v w eq
    have mk : M.mulVec (v-w) = 0 := by rw [Matrix.mulVec_sub, eq, sub_self]
    have hk := (hankel_kernel C hc d (v-w)).mp mk
    let p := vectorPolynomial (v-w)
    have hp : p = 0 := by
      by_contra h0
      have subset : S.image (sampleAtom d) ⊆ p.roots.toFinset := by
        intro x hx
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots h0).mpr (hk a ha))
      have bound := ((Finset.card_le_card subset).trans (Multiset.toFinset_card_le p.roots)).trans p.card_roots'
      rw [Finset.card_image_of_injective S (sampleAtom_injective hd)] at bound
      exact (not_lt_of_ge (hm'.trans bound)) (vectorPolynomial_degree hm (v-w))
    apply sub_eq_zero.mp
    funext i
    rw [← vectorPolynomial_coeff (v-w) i, show vectorPolynomial (v-w) = 0 from hp,
      Polynomial.coeff_zero]
    rfl
  · let P := atomPolynomial S d
    let v (i : Fin (r+1)) : ℝ := P.coeff i.val
    have deg : P.natDegree = r := atomPolynomial_degree S d
    have pv : vectorPolynomial v = P := vectorPolynomial_of_coeff P (by omega)
    have mk : (hankel (curve C) d (r+1)).mulVec v = 0 := by
      apply (hankel_kernel C hc d v).mpr
      intro a ha
      rw [pv]
      exact (atomPolynomial_eval_zero S hd a).mpr ha
    by_contra hnonzero
    have zero : v = 0 := Matrix.mulVec_injective_of_det_ne_zero hnonzero (by simpa using mk)
    have equal := congrFun zero (Fin.last r)
    change P.coeff r = 0 at equal
    have one := (atomPolynomial_monic S d).coeff_natDegree
    change P.coeff P.natDegree = 1 at one
    rw [deg, equal] at one
    norm_num at one

private theorem equal_polynomial_moments (C D : List Coord) (d : ℝ) (m : ℕ)
    (same : ∀ j : ℕ, j ≤ m → curve C (j*d) = curve D (j*d))
    (p : Polynomial ℝ) (hp : p.natDegree ≤ m) :
    (∑ a ∈ subsetRates C, rateWeight C a * p.eval (sampleAtom d a)) =
      ∑ a ∈ subsetRates D, rateWeight D a * p.eval (sampleAtom d a) := by
  have ev (x : ℝ) : p.eval x = ∑ j ∈ Finset.range (m+1), p.coeff j * x^j :=
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp) x
  have expand (E : List Coord) :
      (∑ a ∈ subsetRates E, rateWeight E a * p.eval (sampleAtom d a)) =
        ∑ j ∈ Finset.range (m+1), p.coeff j * curve E (j*d) := by
    simp_rw [ev, curve_sample, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by ring
  rw [expand, expand]
  exact Finset.sum_congr rfl fun j hj => congrArg (p.coeff j * ·) (same j (by simpa using hj))

theorem finite_observations (C D : List Coord) (hc : ∀ c∈C,c.good) (hd : ∀ c∈D,c.good)
    (d : ℝ) (hpos : 0<d)
    (same : ∀ j : ℕ,j≤2*(subsetRates C).card → curve C (j*d)=curve D (j*d)) : C.Perm D := by
  let S := subsetRates C
  let T := subsetRates D
  let P := atomPolynomial S d
  have pdeg : P.natDegree = S.card := atomPolynomial_degree S d
  have pzero (a : ℝ) : P.eval (sampleAtom d a) = 0 ↔ a ∈ S :=
    atomPolynomial_eval_zero S hpos a
  have eq := equal_polynomial_moments C D d (2*S.card) same (P^2) (by
    rw [Polynomial.natDegree_pow, pdeg])
  simp only [Polynomial.eval_pow] at eq
  have zeroS : (∑ a ∈ S, rateWeight C a * (P.eval (sampleAtom d a))^2) = 0 :=
    Finset.sum_eq_zero fun a ha => by rw [(pzero a).mpr ha, zero_pow (by decide), mul_zero]
  rw [zeroS] at eq
  have terms := (Finset.sum_eq_zero_iff_of_nonneg (s := T)
    (fun a ha => mul_nonneg (rateWeight_pos D hd ha).le
      (sq_nonneg (P.eval (sampleAtom d a))))).mp eq.symm
  have sub : T ⊆ S := by
    intro a ha
    have h := (mul_eq_zero.mp (terms a ha)).resolve_left (rateWeight_pos D hd ha).ne'
    exact (pzero a).mp (by simpa using h)
  have weights (a : ℝ) (ha : a ∈ S) :
      rateWeight C a = if a ∈ T then rateWeight D a else 0 := by
    let Q := atomPolynomial (S.erase a) d
    have qdeg : Q.natDegree ≤ 2*S.card := by
      rw [atomPolynomial_degree]
      have := Finset.card_le_card (Finset.erase_subset a S)
      omega
    have qeval (x : ℝ) (hx : x ∈ S) :
        Q.eval (sampleAtom d x) = if x = a then Q.eval (sampleAtom d a) else 0 := by
      split
      · rename_i he
        rw [he]
      · rename_i he
        exact (atomPolynomial_eval_zero (S.erase a) hpos x).mpr (Finset.mem_erase.mpr ⟨he, hx⟩)
    have sameQ := equal_polynomial_moments C D d (2*S.card) same Q qdeg
    have first : (∑ x ∈ S, rateWeight C x * Q.eval (sampleAtom d x)) =
        rateWeight C a * Q.eval (sampleAtom d a) := by
      trans ∑ x ∈ S, if x = a then rateWeight C x * Q.eval (sampleAtom d a) else 0
      · exact Finset.sum_congr rfl fun x hx => by rw [qeval x hx, mul_ite, mul_zero]
      · simp [ha]
    have second : (∑ x ∈ T, rateWeight D x * Q.eval (sampleAtom d x)) =
        (if a ∈ T then rateWeight D a else 0) * Q.eval (sampleAtom d a) := by
      trans ∑ x ∈ T, if x = a then rateWeight D x * Q.eval (sampleAtom d a) else 0
      · exact Finset.sum_congr rfl fun x hx => by rw [qeval x (sub hx), mul_ite, mul_zero]
      · simp [Finset.sum_ite_eq', ite_mul]
    rw [first, second] at sameQ
    have nonzero : Q.eval (sampleAtom d a) ≠ 0 := by
      intro h
      have bad := (atomPolynomial_eval_zero (S.erase a) hpos a).mp h
      simp at bad
    exact (mul_left_inj' nonzero).mp sameQ
  have TS : T = S := Finset.Subset.antisymm sub (by
    intro a ha
    by_contra hn
    have hw := weights a ha
    rw [ite_eq_right hn] at hw
    exact (rateWeight_pos C hc ha).ne' hw)
  apply curve_identifies C D hc hd
  intro t _
  rw [curve_expansion C t, curve_expansion D t]
  have eqSets : subsetRates D = subsetRates C := TS
  rw [eqSets]
  refine Finset.sum_congr rfl fun a ha => congrArg (· * Real.exp (-a*t)) ?_
  simpa [show a ∈ T from TS.symm ▸ ha] using weights a ha

end Moments

end NeighbourWalk
