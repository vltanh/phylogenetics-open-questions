module
public import TripletRegion.Defs
public noncomputable section
namespace TripletRegion
open MeasureTheory Set Filter
open scoped BigOperators Topology Classical

theorem match_cells (o i : Taxon) (u a b : ℝ) :
    «matches» (probs o u a b) i=if i=o then pairMatch u b else pairMatch u a := by
  fin_cases o <;> fin_cases i <;> simp [probs,«matches»,oddCell]

theorem normalization (o : Taxon) (u a b : ℝ) : ∑ i,probs o u a b i=1 := by
  fin_cases o <;> simp [probs,Fin.sum_univ_succ] <;> ring

theorem recover_fidelity (u c : ℝ) (hu : u<1) (hc : 0 ≤ c) :
    Real.sqrt ((pairMatch u c-u)/(1-u))=c := by
  have h : (pairMatch u c-u)/(1-u)=c^2 := by
    unfold pairMatch; field_simp [sub_ne_zero.mpr hu.ne']; ring
  rw [h,Real.sqrt_sq hc]

theorem response_actual (u a b : ℝ) (hu : u<1) (hb : 0 ≤ b) :
    response (pairMatch u b) (pairMatch u a) u=
      triple u (pairMatch u b) (pairMatch u a) b := by
  rw [response,recover_fidelity u b hu hb]

theorem slope_endpoints (u b : ℝ) (hu : u<1) (hb : 0<b) :
    let H := pairMatch u b
    let A := 2*u+(1-2*u)*b
    let dA := 2*(1-b)-(1-2*u)*(1-b^2)/(2*b*(1-u))
    (H-A=-(1-b)*((1-u)*b+u)) ∧
    (H-A+(H-u)*dA=-(1-b)^2*((3-2*u)*b+2*u)/2) := by
  dsimp [pairMatch]
  constructor
  · ring
  · field_simp [sub_ne_zero.mpr hu.ne',hb.ne']; ring

theorem response_decreases (H D : ℝ) (hD : 0<D) (hDH : D ≤ H) (hH : H<1) :
    StrictAntiOn (response H D) (Icc 0 (min D (1/2:ℝ))) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc ..)
  · intro u hu
    have une : 1-u≠0 := by have := hu.2.trans (min_le_right D (1/2:ℝ)); linarith
    unfold response triple
    fun_prop (disch := assumption)
  · intro u hi
    rw [interior_Icc] at hi
    obtain ⟨hu,ht⟩ := hi
    have ud := lt_of_lt_of_le ht (min_le_left D (1/2:ℝ))
    have uh := lt_of_lt_of_le ht (min_le_right D (1/2:ℝ))
    have dpos : 0<1-u := by linarith
    have rad : 0<(H-u)/(1-u) := div_pos (by linarith) dpos
    let b := Real.sqrt ((H-u)/(1-u))
    have bp : 0<b := Real.sqrt_pos.mpr rad
    have bs : b^2=(H-u)/(1-u) := Real.sq_sqrt rad.le
    have Hrep : H=pairMatch u b := by
      unfold pairMatch
      have ht := (eq_div_iff dpos.ne').mp bs
      linarith
    have b1 : b<1 := by
      have hrad : (H-u)/(1-u)<1 := (div_lt_one dpos).mpr (by linarith)
      nlinarith
    let dA := 2*(1-b)-(1-2*u)*(1-b^2)/(2*b*(1-u))
    let A := 2*u+(1-2*u)*b
    have slope : deriv (response H D) u=H-A+(D-u)*dA := by
      have id' := hasDerivAt_id u
      have num := (hasDerivAt_const u H).sub id'
      have den := (hasDerivAt_const u (1:ℝ)).sub id'
      have ratio : HasDerivAt (fun v : ℝ => (H-v)/(1-v)) ((H-1)/(1-u)^2) u := by
        convert num.div den dpos.ne' using 1 <;> first | rfl |
          simp only [Pi.sub_apply, id_eq] <;> ring
      let db := -(1-b^2)/(2*b*(1-u))
      have bprime : HasDerivAt (fun v : ℝ => Real.sqrt ((H-v)/(1-v))) db u := by
        convert ratio.sqrt rad.ne' using 1
        change db = ((H-1)/(1-u)^2)/(2*b)
        dsimp [db]
        rw [Hrep]
        unfold pairMatch
        field_simp [bp.ne', dpos.ne']
        <;> ring
      have left := id'.mul (hasDerivAt_const u H)
      have factor := (hasDerivAt_const u D).sub id'
      have twice := (hasDerivAt_const u (2:ℝ)).mul id'
      have affine := twice.add (((hasDerivAt_const u (1:ℝ)).sub twice).mul bprime)
      have final : HasDerivAt (response H D) (H-A+(D-u)*dA) u := by
        convert left.add (factor.mul affine) using 1
        · funext v
          rfl
        · change H-A+(D-u)*dA =
              1*H+u*0 + ((0-1)*A+(D-u)*(0*u+2*1+((0-(0*u+2*1))*b+(1-2*u)*db)))
          dsimp [dA, db]
          ring
      exact final.deriv
    have e := slope_endpoints u b (by linarith) bp
    change pairMatch u b-A=_ ∧ pairMatch u b-A+(pairMatch u b-u)*dA=_ at e
    rw [←Hrep] at e
    have low : H-A<0 := by
      rw [e.1]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr b1))
        (add_pos (mul_pos dpos bp) hu)
    have high : H-A+(H-u)*dA<0 := by
      rw [e.2]
      have j : 0<(3-2*u)*b+2*u := add_pos (mul_pos (by linarith) bp) (by linarith)
      nlinarith [mul_pos (sq_pos_of_pos (sub_pos.mpr b1)) j]
    rw [slope]
    by_cases h : 0 ≤ dA
    · nlinarith [mul_nonneg (sub_nonneg.mpr hDH) h]
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ud.le) (le_of_not_ge h)]

private theorem pop_bounds (x : Param) (hx : x.good) :
    let u := (x.s:ℝ)⁻¹
    0<u ∧ u ≤ 1/2 ∧ u<pairMatch u x.a ∧ pairMatch u x.a<pairMatch u x.b ∧
      pairMatch u x.b<1 := by
  obtain ⟨hs,ha,hab,hb⟩ := hx
  have hs' : (2:ℝ) ≤ x.s := by exact_mod_cast hs
  have spos : 0<(x.s:ℝ) := by linarith
  have half : (x.s:ℝ)⁻¹ ≤ 1/2 := by rw [inv_eq_one_div]; apply one_div_le_one_div_of_le <;> linarith
  dsimp; refine ⟨inv_pos.mpr spos,half,?_,?_,?_⟩ <;> unfold pairMatch
  · nlinarith [mul_pos (show 0<1-(x.s:ℝ)⁻¹ by linarith) (sq_pos_of_pos ha)]
  · have h := mul_pos (show 0<1-(x.s:ℝ)⁻¹ by linarith)
        (mul_pos (sub_pos.mpr hab) (add_pos (lt_trans ha hab) ha))
    nlinarith
  · have h := mul_pos (show 0<1-(x.s:ℝ)⁻¹ by linarith)
        (mul_pos (sub_pos.mpr hb) (show 0<1+x.b by linarith))
    nlinarith

private theorem reconstruct_cells (p q : Law) (p_total : ∑ i, p i = 1) (q_total : ∑ i, q i = 1)
    (J : p 4 = q 4) (pairs : ∀ i, «matches» p i = «matches» q i) : p = q := by
  have cell (i : Taxon) : p (oddCell i) = q (oddCell i) :=
    add_right_cancel ((pairs i).trans (congrArg (q (oddCell i) + ·) J.symm))
  have one : p 1 = q 1 := cell 0
  have two : p 2 = q 2 := cell 1
  have three : p 3 = q 3 := cell 2
  have zero : p 0 = q 0 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at p_total q_total
    change p 0 + (p 1 + (p 2 + (p 3 + p 4))) = 1 at p_total
    change q 0 + (q 1 + (q 2 + (q 3 + q 4))) = 1 at q_total
    linarith
  funext i
  fin_cases i
  · exact zero
  · exact one
  · exact two
  · exact three
  · exact J

theorem image_iff (p : Law) (hp : law p) : (∃ x : Param, x.good ∧ x.p=p) ↔ imageTest p := by
  constructor
  · rintro ⟨x, good, rfl⟩
    obtain ⟨_, half, d, h, one⟩ := pop_bounds x good
    have nonneg : 0 ≤ x.b := (good.2.1.trans good.2.2.1).le
    refine ⟨x.o, x.s, pairMatch (x.s:ℝ)⁻¹ x.b, pairMatch (x.s:ℝ)⁻¹ x.a, good.1, d, h, one, ?_, ?_⟩
    · intro i
      exact match_cells _ _ _ _ _
    · have hu : (x.s:ℝ)⁻¹ < 1 := half.trans_lt (by norm_num)
      rw [response_actual _ _ _ hu nonneg]
      rfl
  · rintro ⟨o, s, H, D, hs, d, order, last, pairs, J⟩
    let u := (s:ℝ)⁻¹
    let a := Real.sqrt ((D-u)/(1-u))
    let b := Real.sqrt ((H-u)/(1-u))
    have hs' : (2:ℝ) ≤ s := by exact_mod_cast hs
    have hu : u < 1 := inv_lt_one_of_one_lt₀ (by linarith : (1:ℝ) < s)
    have den : 0 < 1-u := sub_pos.mpr hu
    have da : 0 < (D-u)/(1-u) := div_pos (sub_pos.mpr d) den
    have db : 0 < (H-u)/(1-u) := div_pos (sub_pos.mpr (d.trans order)) den
    have ab : a < b := Real.sqrt_lt_sqrt da.le
      (div_lt_div_of_pos_right (sub_lt_sub_right order u) den)
    have b1 : b < 1 := by
      have hh : (H-u)/(1-u) < 1 := (div_lt_one den).2 (by linarith)
      simpa using Real.sqrt_lt_sqrt db.le hh
    have mapD : pairMatch u a = D := by
      change u + (1-u)*(Real.sqrt ((D-u)/(1-u)))^2 = D
      rw [Real.sq_sqrt da.le]
      field_simp [den.ne'] <;> ring
    have mapH : pairMatch u b = H := by
      change u + (1-u)*(Real.sqrt ((H-u)/(1-u)))^2 = H
      rw [Real.sq_sqrt db.le]
      field_simp [den.ne'] <;> ring
    refine ⟨⟨o, s, a, b⟩, ⟨hs, Real.sqrt_pos.mpr da, ab, b1⟩, ?_⟩
    change probs o u a b = p
    apply reconstruct_cells _ _ (normalization _ _ _ _) hp.2
    · have expansion := response_actual u a b hu (Real.sqrt_nonneg _)
      rw [mapD, mapH] at expansion
      change triple u (pairMatch u b) (pairMatch u a) b = p 4
      rw [mapD, mapH]
      exact expansion.symm.trans J
    · intro i
      rw [match_cells, mapH, mapD, pairs i]

theorem model_law (x : Param) (hx : x.good) : law x.p := by
  obtain ⟨hu,hu2,hD,hDH,hH⟩ := pop_bounds x hx
  let u := (x.s:ℝ)⁻¹
  let H := pairMatch u x.b
  let D := pairMatch u x.a
  let J := triple u H D x.b
  have hb := hx.2.2.2
  have ha := hx.2.1
  have hab := hx.2.2.1
  have hA : 0 ≤ 2*u+(1-2*u)*x.b := by
    have slope : 0 ≤ 1-2*u := by dsimp [u]; linarith
    exact add_nonneg (mul_nonneg (by norm_num) hu.le) (mul_nonneg slope (ha.trans hab).le)
  have jpos : 0 ≤ J := add_nonneg (mul_nonneg hu.le (le_trans hu.le (le_trans hD.le hDH.le)))
    (mul_nonneg (sub_nonneg.mpr hD.le) hA)
  have cross : 0 ≤ D-J := by
    have rhs : D-J=u*(1-H)+(D-u)*(1-2*u)*(1-x.b) := by dsimp [J,triple]; ring
    rw [rhs]
    have t : 0 ≤ 1-2*u := by dsimp [u]; linarith
    exact add_nonneg (mul_nonneg hu.le (sub_nonneg.mpr hH.le))
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr hD.le) t) (sub_nonneg.mpr hb.le))
  have sister : 0 ≤ H-J := by change 0 ≤ H-J; linarith
  have allDiff : 0 ≤ 1-H-2*D+2*J := by
    have ident : 1-H-2*D+2*J=(1-u)*(1-2*u)*(1-x.b)*(1+x.b-2*x.a^2) := by
      dsimp [J,H,D,triple,pairMatch]; ring
    have a2 : x.a^2 ≤ x.a := by nlinarith [mul_nonneg ha.le (show 0 ≤ 1-x.a by linarith)]
    have t : 0 ≤ 1-2*u := by dsimp [u]; linarith
    rw [ident]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by dsimp [u]; linarith) t)
      (sub_nonneg.mpr hb.le)) (by linarith)
  constructor
  · intro i
    fin_cases i <;> simp only [Param.p,probs,Matrix.cons_val_zero,Matrix.cons_val_succ,
      Matrix.head_cons] <;> split_ifs <;> first | exact allDiff | exact sister | exact cross | exact jpos
  · exact normalization _ _ _ _

theorem population_identifies (x y : Param) (hx : x.good) (hy : y.good) (same : x.p=y.p) : x=y := by
  obtain ⟨ux,hux,dx,dhx,hx1⟩ := pop_bounds x hx
  obtain ⟨uy,huy,dy,dhy,hy1⟩ := pop_bounds y hy
  have matchesSame (i : Taxon) :
      (if i=x.o then pairMatch (x.s:ℝ)⁻¹ x.b else pairMatch (x.s:ℝ)⁻¹ x.a)=
      (if i=y.o then pairMatch (y.s:ℝ)⁻¹ y.b else pairMatch (y.s:ℝ)⁻¹ y.a) := by
    simpa [Param.p,match_cells] using congrArg (fun p => «matches» p i) same
  have ho : x.o=y.o := by
    by_contra h
    have r := matchesSame x.o
    have t := matchesSame y.o
    simp [h,Ne.symm h] at r t
    linarith
  have hi : ∃ i : Taxon, i≠x.o := by
    by_cases h : (0:Taxon)=x.o
    · exact ⟨1,by rw [←h]; decide⟩
    · exact ⟨0,h⟩
  obtain ⟨i,hi⟩ := hi
  have H := matchesSame x.o
  have D := matchesSame i
  simp [←ho,hi] at H D
  have J : triple (x.s:ℝ)⁻¹ (pairMatch (x.s:ℝ)⁻¹ x.b) (pairMatch (x.s:ℝ)⁻¹ x.a) x.b=
      triple (y.s:ℝ)⁻¹ (pairMatch (y.s:ℝ)⁻¹ y.b) (pairMatch (y.s:ℝ)⁻¹ y.a) y.b := by
    simpa [Param.p,probs] using congrFun same 4
  have ux1 : (x.s:ℝ)⁻¹<1 := by linarith
  have uy1 : (y.s:ℝ)⁻¹<1 := by linarith
  rw [←response_actual _ _ _ ux1 (le_of_lt (lt_trans hx.2.1 hx.2.2.1)),
      ←response_actual _ _ _ uy1 (le_of_lt (lt_trans hy.2.1 hy.2.2.1)),←H,←D] at J
  have hu := (response_decreases _ _ (lt_trans ux dx) dhx.le hx1).injOn
    (show (x.s:ℝ)⁻¹∈Icc 0 (min (pairMatch (x.s:ℝ)⁻¹ x.a) (1/2:ℝ)) from
      ⟨ux.le,le_min dx.le hux⟩)
    (show (y.s:ℝ)⁻¹∈Icc 0 (min (pairMatch (x.s:ℝ)⁻¹ x.a) (1/2:ℝ)) from
      ⟨uy.le,le_min (D ▸ dy.le) huy⟩) J
  have hs : x.s=y.s := by exact_mod_cast inv_injective hu
  have eqf (c d : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d)
      (e : pairMatch (x.s:ℝ)⁻¹ c=pairMatch (y.s:ℝ)⁻¹ d) : c=d := by
    rw [←recover_fidelity _ _ ux1 hc, e,hu,recover_fidelity _ _ uy1 hd]
  exact Param.ext ho hs (eqf _ _ hx.2.1.le hy.2.1.le D)
    (eqf _ _ (lt_trans hx.2.1 hx.2.2.1).le (lt_trans hy.2.1 hy.2.2.1).le H)

theorem infinite_limit (H D : ℝ) : response H D 0=D*Real.sqrt H := by
  simp [response,triple]

theorem star_symmetry (o t : Taxon) (u a : ℝ) : probs o u a a=probs t u a a := by
  simp [probs]

theorem zero_time_law (o : Taxon) (u a : ℝ) : ∀ i, «matches» (probs o u a 1) i=
    (if i=o then 1 else pairMatch u a) ∧ probs o u a 1 4=pairMatch u a := by
  intro i; rw [match_cells]; simp [probs,pairMatch,triple]

theorem zero_rate_law (o : Taxon) (u : ℝ) : probs o u 1 1=![0,0,0,0,1] := by
  fin_cases o <;> ext i <;> fin_cases i <;> simp [probs,pairMatch,triple] <;> ring

private theorem sum_countv (v : List Cell) : (∑ i, countv v i) = v.length := by
  unfold countv
  simp_rw [← Multiset.coe_count]
  exact Multiset.sum_count_eq_card (fun _ _ => Finset.mem_univ _)

private theorem countv_append (v : List Cell) (j : Cell) :
    countv (v ++ [j]) = Function.update (countv v) j (countv v j + 1) := by
  funext i
  by_cases eq : i = j
  · subst i
    simp [countv]
  · rw [Function.update_of_ne eq]
    unfold countv
    rw [List.count_append]
    simp [Ne.symm eq]

private theorem predictive_step (v : List Cell) (j : Cell) :
    predictive (countv (v ++ [j])) =
      predictive (countv v) * ((countv v j + 1 : ℝ) / (v.length + 5)) := by
  unfold predictive
  rw [sum_countv, sum_countv, List.length_append, List.length_singleton]
  have factor : (∏ i, (countv (v ++ [j]) i).factorial) =
      (∏ i, (countv v i).factorial) * (countv v j + 1) := by
    rw [countv_append]
    have update : (fun i => (Function.update (countv v) j (countv v j + 1) i).factorial) =
        Function.update (fun i => (countv v i).factorial) j (countv v j + 1).factorial := by
      funext i
      by_cases eq : i = j
      · subst i
        simp
      · simp [eq]
    rw [update, Finset.prod_update_of_mem (Finset.mem_univ j),
      ← Finset.prod_erase_mul Finset.univ (fun i => (countv v i).factorial) (Finset.mem_univ j),
      Finset.sdiff_singleton_eq_erase, Nat.factorial_succ]
    ring
  rw [factor]
  have suc : v.length + 1 + 4 = (v.length + 4) + 1 := by omega
  rw [suc, Nat.factorial_succ]
  push_cast
  field_simp
  ring

private theorem predictive_children (v : List Cell) :
    ∑ j : Cell, predictive (countv (v ++ [j])) = predictive (countv v) := by
  simp_rw [predictive_step, ← Finset.mul_sum, ← Finset.sum_div]
  rw [Finset.sum_add_distrib, ← Nat.cast_sum, sum_countv]
  have ones : ∑ _ : Cell, (1:ℝ) = 5 := by norm_num
  rw [ones, div_self (by positivity), mul_one]

private theorem likelihood_append (p : Law) (v : List Cell) (j : Cell) :
    likelihood (countv (v ++ [j])) p = likelihood (countv v) p * p j := by
  unfold likelihood
  rw [countv_append]
  have update : (fun i => p i ^ (Function.update (countv v) j (countv v j + 1) i)) =
      Function.update (fun i => p i ^ countv v i) j (p j ^ (countv v j + 1)) := by
    funext i
    by_cases eq : i = j
    · subst i
      simp
    · simp [eq]
  rw [update, Finset.prod_update_of_mem (Finset.mem_univ j),
    ← Finset.prod_erase_mul Finset.univ (fun i => p i ^ countv v i) (Finset.mem_univ j),
    Finset.sdiff_singleton_eq_erase, pow_succ]
  ring

private theorem sum_branch {n : ℕ} (f : (Fin (n+1) → Cell) → ℝ) :
    (∑ z, f z) = ∑ j : Cell, ∑ z : Fin n → Cell, f (Fin.cons j z) := by
  have eq := Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => Cell))
    (fun y => f (Fin.cons y.1 y.2)) f (fun _ => rfl)
  rw [Fintype.sum_prod_type] at eq
  exact eq.symm

private theorem iid_sum (p : Law) (hp : law p) (N : ℕ) :
    (∑ z : Fin N → Cell, ∏ i, p (z i)) = 1 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_branch]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp_rw [← Finset.mul_sum, ih, mul_one]
    exact hp.2

private def prefixReject {N : ℕ} (v : List Cell) (z : Fin N → Cell) (p : Law) (alpha : ℝ) :=
  ∃ m ≤ N, ¬ retain (countv (v ++ (List.ofFn z).take m)) alpha p

private theorem prefix_child {N : ℕ} (v : List Cell) (j : Cell) (z : Fin N → Cell)
    (p : Law) (alpha : ℝ) (keep : retain (countv v) alpha p) :
    prefixReject v (Fin.cons j z) p alpha ↔ prefixReject (v ++ [j]) z p alpha := by
  unfold prefixReject
  rw [List.ofFn_cons]
  constructor
  · rintro ⟨m, bound, reject⟩
    cases m with
    | zero => exact (reject (by simpa using keep)).elim
    | succ m =>
      exact ⟨m, by omega, by simpa [List.take_succ_cons, List.append_assoc] using reject⟩
  · rintro ⟨m, bound, reject⟩
    exact ⟨m+1, by omega, by simpa [List.take_succ_cons, List.append_assoc] using reject⟩

private noncomputable def rejectWeight (p : Law) (alpha : ℝ) (N : ℕ) (v : List Cell) : ℝ :=
  ∑ z : Fin N → Cell, if prefixReject v z p alpha then
    likelihood (countv v) p * ∏ i, p (z i) else 0

private theorem weighted_reject (p : Law) (hp : law p) (alpha : ℝ) (ha : 0 < alpha)
    (N : ℕ) (v : List Cell) :
    rejectWeight p alpha N v ≤ alpha * predictive (countv v) := by
  induction N generalizing v with
  | zero =>
    by_cases keep : retain (countv v) alpha p
    · have never (z : Fin 0 → Cell) : ¬ prefixReject v z p alpha := by
        rintro ⟨m, bound, reject⟩
        have : m = 0 := by omega
        exact reject (by simpa [this] using keep)
      simp [rejectWeight, never]
      unfold predictive
      positivity
    · have always (z : Fin 0 → Cell) : prefixReject v z p alpha := ⟨0, by omega, by simpa⟩
      simpa [rejectWeight, always, retain, not_lt] using keep
  | succ n ih =>
    by_cases keep : retain (countv v) alpha p
    · have expand : rejectWeight p alpha (n+1) v =
          ∑ j : Cell, rejectWeight p alpha n (v ++ [j]) := by
        unfold rejectWeight
        rw [sum_branch]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro z _
        rw [prefix_child v j z p alpha keep, likelihood_append, Fin.prod_univ_succ]
        simp [mul_assoc]
      rw [expand]
      calc
        _ ≤ ∑ j : Cell, alpha * predictive (countv (v ++ [j])) :=
          Finset.sum_le_sum (fun j _ => ih (v ++ [j]))
        _ = alpha * predictive (countv v) := by rw [← Finset.mul_sum, predictive_children]
    · have always (z : Fin (n+1) → Cell) : prefixReject v z p alpha := ⟨0, by omega, by simpa⟩
      unfold rejectWeight
      simp_rw [ite_eq_left (always _)]
      rw [← Finset.mul_sum, iid_sum p hp, mul_one]
      exact le_of_not_gt keep

theorem coverage {N : ℕ} (p : Law) (hp : law p) (alpha : ℝ) (ha : 0<alpha ∧ alpha<1) :
    (∑ z : Fin N → Cell, if bad z p alpha then ∏ i,p (z i) else 0) ≤ alpha := by
  have weight := weighted_reject p hp alpha ha.1 N []
  have emptyL : likelihood (countv []) p = 1 := by simp [likelihood, countv]
  have emptyQ : predictive (countv []) = 1 := by norm_num [predictive, countv, Nat.factorial]
  calc
    _ = rejectWeight p alpha N [] := by
      unfold rejectWeight
      apply Finset.sum_congr rfl
      intro z _
      have same : prefixReject [] z p alpha ↔ bad z p alpha := by
        simp [prefixReject, bad]
      by_cases hit : bad z p alpha
      · simp [hit, same.mpr hit, emptyL]
      · have other : ¬ prefixReject [] z p alpha := fun h => hit (same.mp h)
        simp [hit, other]
    _ ≤ alpha := by simpa only [emptyQ, mul_one] using weight


theorem parameter_coverage {N : ℕ} (x : Param) (hx : x.good) (alpha : ℝ) (ha : 0<alpha ∧ alpha<1) :
    (∑ z : Fin N → Cell, if bad z x.p alpha then ∏ i,x.p (z i) else 0) ≤ alpha := by
  exact coverage x.p (model_law x hx) alpha ha

theorem kl_contraction (n : Counts) (p : Law) (hp : law p) (alpha : ℝ)
    (ha : 0<alpha ∧ alpha<1) (pos : 0<∑ i,n i) (h : retain n alpha p) :
    KL (empirical n) p<Real.log ((((∑ i,n i)+4).choose 4:ℝ)/alpha)/(∑ i,n i) := by
  classical
  let N : ℕ := ∑ i, n i
  let q := empirical n
  let M : ℝ := Nat.multinomial Finset.univ n
  let C : ℝ := (N+4).choose 4
  have hN : (0:ℝ) < N := by exact_mod_cast pos
  have hM : 0 < M := by
    dsimp [M]
    exact_mod_cast Nat.multinomial_pos Finset.univ n
  have hC : 0 < C := by
    dsimp [C]
    exact_mod_cast Nat.choose_pos (by omega : 4 ≤ N + 4)
  have qeq (i : Cell) : q i = (n i : ℝ) / N := by
    simp [q, empirical, N, Nat.cast_sum]
  have qlaw : law q := by
    constructor
    · intro i
      rw [qeq]
      positivity
    · simp_rw [qeq]
      rw [← Finset.sum_div, ← Nat.cast_sum]
      exact div_self hN.ne'
  have qpow (i : Cell) : 0 < (q i)^n i := by
    by_cases ni : n i = 0
    · simp [ni]
    · rw [qeq]
      exact pow_pos (div_pos (by exact_mod_cast Nat.pos_of_ne_zero ni) hN) _
  have qL : 0 < likelihood n q := Finset.prod_pos (fun i _ => qpow i)
  have Q : 0 < predictive n := by unfold predictive; positivity
  have pL : 0 < likelihood n p := (mul_pos ha.1 Q).trans h
  have ppow (i : Cell) : (p i)^n i ≠ 0 := by
    intro zero
    exact pL.ne' (Finset.prod_eq_zero (Finset.mem_univ i) zero)
  have hqtype : M * likelihood n q ≤ 1 := by
    have key : n ∈ Finset.piAntidiag (Finset.univ : Finset Cell) N := by
      simp [Finset.mem_piAntidiag, N]
    have total := Finset.sum_pow_eq_sum_piAntidiag Finset.univ q N
    rw [qlaw.2, one_pow] at total
    rw [total]
    exact Finset.single_le_sum
      (f := fun k => (Nat.multinomial Finset.univ k : ℝ) * ∏ i, q i ^ k i)
      (fun k _ => mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg
        (fun i _ => pow_nonneg (qlaw.1 i) _))) key
  have factors : C * predictive n * M = 1 := by
    have choiceNat := Nat.add_choose_mul_factorial_mul_factorial N 4
    have choice : C * (N.factorial : ℝ) * 24 = ((N+4).factorial : ℝ) := by
      norm_num [C] at *
      exact_mod_cast choiceNat
    have mult : (∏ i, ((n i).factorial : ℝ)) * M = (N.factorial : ℝ) := by
      dsimp [M, N]
      exact_mod_cast Nat.multinomial_spec Finset.univ n
    unfold predictive
    push_cast
    change C * (24 * (∏ i, ((n i).factorial : ℝ)) / ((N + 4).factorial : ℝ)) * M = 1
    have den : ((N+4).factorial : ℝ) ≠ 0 := by positivity
    field_simp
    calc
      (C * 24 * ∏ i, ((n i).factorial : ℝ)) * M =
        C * ((∏ i, ((n i).factorial : ℝ)) * M) * 24 := by ring
      _ = ((N+4).factorial : ℝ) := by rw [mult, choice]
  have bound : likelihood n q ≤ C * predictive n := by
    apply le_of_mul_le_mul_right _ hM
    rw [factors, mul_comm _ M]
    exact hqtype
  have ratio : likelihood n q / likelihood n p < C / alpha := by
    apply (div_lt_div_iff₀ pL ha.1).2
    calc
      likelihood n q * alpha ≤ C * predictive n * alpha :=
        mul_le_mul_of_nonneg_right bound ha.1.le
      _ = C * (alpha * predictive n) := by ring
      _ < C * likelihood n p := mul_lt_mul_of_pos_left h hC
  have logs :
      Real.log (likelihood n q / likelihood n p) = (N : ℝ) * KL q p := by
    rw [Real.log_div qL.ne' pL.ne']
    unfold likelihood KL
    rw [Real.log_prod (fun i _ => (qpow i).ne'), Real.log_prod (fun i _ => ppow i),
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.log_pow, Real.log_pow]
    by_cases ni : n i = 0
    · simp [ni, qeq]
    · have qpos : 0 < q i := by
        rw [qeq]
        exact div_pos (by exact_mod_cast Nat.pos_of_ne_zero ni) hN
      have pne : p i ≠ 0 := by
        intro hi
        exact ppow i (by simp [hi, ni])
      have ppos : 0 < p i := lt_of_le_of_ne (hp.1 i) pne.symm
      rw [ite_eq_right qpos.ne', Real.log_div qpos.ne' ppos.ne', qeq]
      field_simp
  change KL q p < Real.log (C / alpha) / (N : ℝ)
  apply (lt_div_iff₀ hN).2
  rw [mul_comm, ← logs]
  exact Real.strictMonoOn_log (div_pos qL pL) (div_pos hC ha.1) ratio

theorem stable_inverse (x : Param) (hx : x.good) (xs : ℕ → Param) (hs : ∀ n,(xs n).good)
    (h : Tendsto (fun n => lawDistance (xs n).p x.p) atTop (nhds 0)) :
    (∀ᶠ n in atTop,(xs n).o=x.o ∧ (xs n).s=x.s) ∧
    Tendsto (fun n => (xs n).rate) atTop (nhds x.rate) ∧
    Tendsto (fun n => (xs n).time) atTop (nhds x.time) := by
  let u (y : Param) : ℝ := (y.s:ℝ)⁻¹
  let H (y : Param) : ℝ := pairMatch (u y) y.b
  let D (y : Param) : ℝ := pairMatch (u y) y.a
  have bounds (y : Param) (hy : y.good) :
      0 < u y ∧ u y ≤ 1/2 ∧ u y < D y ∧ D y < H y ∧ H y < 1 :=
    pop_bounds y hy
  obtain ⟨ux, uhalf, lower, senior, upper⟩ := bounds x hx
  have cell (i : Cell) : Tendsto (fun n => (xs n).p i) atTop (𝓝 (x.p i)) := by
    apply tendsto_iff_dist_tendsto_zero.2
    apply squeeze_zero (fun _ => dist_nonneg) _ h
    intro n
    rw [Real.dist_eq]
    exact Finset.single_le_sum (f := fun j => |(xs n).p j - x.p j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have matchLimit (i : Taxon) :
      Tendsto (fun n => «matches» (xs n).p i) atTop (𝓝 («matches» x.p i)) :=
    (cell (oddCell i)).add (cell 4)
  have matchValue (y : Param) (i : Taxon) :
      «matches» y.p i = if i = y.o then H y else D y := match_cells _ _ _ _ _
  have root : ∀ᶠ n in atTop, (xs n).o = x.o := by
    have compare (i : Taxon) (ne : i ≠ x.o) :
        ∀ᶠ n in atTop, «matches» (xs n).p i < «matches» (xs n).p x.o := by
      apply (matchLimit i).eventually_lt (matchLimit x.o)
      simpa [matchValue, ne] using senior
    have every : ∀ᶠ n in atTop,
        ∀ i : Taxon, i ≠ x.o → «matches» (xs n).p i < «matches» (xs n).p x.o := by
      apply Filter.eventually_all.2
      intro i
      by_cases ne : i ≠ x.o
      · exact (compare i ne).mono (fun _ hi _ => hi)
      · exact Eventually.of_forall (fun _ hi => (ne hi).elim)
    filter_upwards [every] with n hn
    by_contra ne
    have reverse := hn (xs n).o ne
    simp [matchValue, Ne.symm ne] at reverse
    exact (not_lt_of_ge (bounds (xs n) (hs n)).2.2.2.1.le) reverse
  obtain ⟨i, hi⟩ : ∃ i : Taxon, i ≠ x.o := by
    by_cases eq : (0:Taxon) = x.o
    · exact ⟨1, by rw [← eq]; decide⟩
    · exact ⟨0, eq⟩
  have hLim : Tendsto (H ∘ xs) atTop (𝓝 (H x)) := by
    have source := matchLimit x.o
    rw [matchValue, ite_eq_left rfl] at source
    apply source.congr'
    filter_upwards [root] with n eq
    simp [matchValue, eq, Function.comp_apply]
  have dLim : Tendsto (D ∘ xs) atTop (𝓝 (D x)) := by
    have source := matchLimit i
    rw [matchValue, ite_eq_right hi] at source
    apply source.congr'
    filter_upwards [root] with n eq
    simp [matchValue, eq, hi, Function.comp_apply]
  have responseValue (y : Param) (hy : y.good) : response (H y) (D y) (u y) = y.p 4 := by
    have lu : u y < 1 := (bounds y hy).2.1.trans_lt (by norm_num)
    exact response_actual _ _ _ lu (hy.2.1.trans hy.2.2.1).le
  have lim : Tendsto (u ∘ xs) atTop (𝓝 (u x)) := by
    apply IsCompact.tendsto_nhds_of_unique_mapClusterPt
      (s := Icc (0:ℝ) (1/2)) isCompact_Icc
    · exact Eventually.of_forall (fun n => ⟨(bounds _ (hs n)).1.le, (bounds _ (hs n)).2.1⟩)
    intro v vr cluster
    obtain ⟨sub, increasing, subLimit⟩ := cluster.tendsto_subseq
    have lifts : Tendsto sub atTop atTop := increasing.tendsto_atTop
    have vD : v ≤ D x := le_of_tendsto_of_tendsto' subLimit (dLim.comp lifts) (fun n =>
      (bounds _ (hs (sub n))).2.2.1.le)
    have A : Tendsto (fun n => response (H (xs (sub n))) (D (xs (sub n))) (u (xs (sub n))))
        atTop (𝓝 (response (H x) (D x) v)) := by
      have sh := hLim.comp lifts
      have sd := dLim.comp lifts
      have vd : (1:ℝ) - v ≠ 0 := by linarith [vr.2]
      unfold response triple
      apply Tendsto.add
      · exact subLimit.mul sh
      apply Tendsto.mul (sd.sub subLimit)
      apply Tendsto.add (tendsto_const_nhds.mul subLimit)
      apply Tendsto.mul (tendsto_const_nhds.sub (tendsto_const_nhds.mul subLimit))
      exact Real.continuous_sqrt.continuousAt.tendsto.comp
        ((sh.sub subLimit).div (tendsto_const_nhds.sub subLimit) vd)
    have B := (cell 4).comp lifts
    have eqTarget : response (H x) (D x) v = x.p 4 := by
      apply tendsto_nhds_unique _ B
      apply A.congr
      intro n
      exact responseValue _ (hs (sub n))
    rw [← responseValue x hx] at eqTarget
    apply (response_decreases (H x) (D x) (ux.trans lower) senior.le upper).injOn
      ⟨vr.1, le_min vD vr.2⟩ ⟨ux.le, le_min lower.le uhalf⟩ eqTarget
  have sizes : Tendsto (fun n => ((xs n).s : ℝ)) atTop (𝓝 (x.s:ℝ)) := by
    simpa [u, Function.comp_def] using lim.inv₀ ux.ne'
  have cardinality : ∀ᶠ n in atTop, (xs n).s = x.s := by
    have eventual := sizes.eventually (Metric.ball_mem_nhds _ (by norm_num : 0 < (1:ℝ)))
    filter_upwards [eventual] with n close
    rw [Real.dist_eq, abs_lt] at close
    by_contra differing
    rcases lt_or_gt_of_ne differing with small | big
    · have step : ((xs n).s:ℝ) + 1 ≤ (x.s:ℝ) := by exact_mod_cast small
      linarith [close.1]
    · have step : (x.s:ℝ) + 1 ≤ ((xs n).s:ℝ) := by exact_mod_cast big
      linarith [close.2]
  have inverseContinuous (F : Param → ℝ) (t : Param → ℝ)
      (tlim : Tendsto (t ∘ xs) atTop (𝓝 (t x)))
      (equal : ∀ y, y.good → Real.sqrt ((t y - u y) / (1-u y)) = F y) :
      Tendsto (F ∘ xs) atTop (𝓝 (F x)) := by
    have den : (1:ℝ) - u x ≠ 0 := by linarith
    have conv : Tendsto (fun n => Real.sqrt ((t (xs n)-u (xs n))/(1-u (xs n)))) atTop
        (𝓝 (Real.sqrt ((t x-u x)/(1-u x)))) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp
        ((tlim.sub lim).div (tendsto_const_nhds.sub lim) den)
    rw [equal _ hx] at conv
    exact conv.congr (fun n => equal _ (hs n))
  have al := inverseContinuous Param.a D dLim (fun y hy =>
    recover_fidelity _ _ ((bounds _ hy).2.1.trans_lt (by norm_num)) hy.2.1.le)
  have bl := inverseContinuous Param.b H hLim (fun y hy =>
    recover_fidelity _ _ ((bounds _ hy).2.1.trans_lt (by norm_num)) (hy.2.1.trans hy.2.2.1).le)
  have a1 : x.a < 1 := hx.2.2.1.trans hx.2.2.2
  have logA := (Real.continuousAt_log hx.2.1.ne').tendsto.comp al
  have logB := (Real.continuousAt_log (hx.2.1.trans hx.2.2.1).ne').tendsto.comp bl
  refine ⟨root.and cardinality, ?_, ?_⟩
  · exact ((tendsto_const_nhds.sub lim).neg).mul logA
  · exact logB.div logA (Real.log_ne_zero_of_pos_of_ne_one hx.2.1 a1.ne)

private def alphabetInterpolate (t a b : ℝ) : ℝ := (1 - t) * a + t * b

private theorem alphabetInterpolate_ge {a b c t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ha : c ≤ a) (hb : c ≤ b) : c ≤ alphabetInterpolate t a b := by
  have n : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have left := mul_le_mul_of_nonneg_left ha n
  have right := mul_le_mul_of_nonneg_left hb ht.1
  unfold alphabetInterpolate
  linarith

private theorem alphabetInterpolate_gt {a b c t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ha : c < a) (hb : c < b) : c < alphabetInterpolate t a b :=
  (lt_min ha hb).trans_le (alphabetInterpolate_ge ht (min_le_left _ _) (min_le_right _ _))

private theorem alphabetInterpolate_lt {a b c t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ha : a < c) (hb : b < c) : alphabetInterpolate t a b < c := by
  have := alphabetInterpolate_gt ht (neg_lt_neg ha) (neg_lt_neg hb)
  unfold alphabetInterpolate at *
  linarith

private theorem alphabetInterpolate_order {a b c d t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h1 : a < b) (h2 : c < d) : alphabetInterpolate t a c < alphabetInterpolate t b d := by
  have := alphabetInterpolate_gt ht (sub_pos.mpr h1) (sub_pos.mpr h2)
  unfold alphabetInterpolate at *
  linarith

private def alphabetMix (p q : Law) (t : ℝ) : Law := fun i => alphabetInterpolate t (p i) (q i)

private theorem alphabetMix_law (p q : Law) (hp : law p) (hq : law q) (t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) : law (alphabetMix p q t) := by
  refine ⟨fun i => alphabetInterpolate_ge ht (hp.1 i) (hq.1 i), ?_⟩
  simp only [alphabetMix, alphabetInterpolate, Finset.sum_add_distrib, ← Finset.mul_sum, hp.2, hq.2]
  ring

private theorem alphabetLikelihood_le_observed (n : Counts) (p : Law) (hp : law p)
    (i : Cell) (seen : 0 < n i) : likelihood n p ≤ p i := by
  have atMost (j : Cell) : p j ≤ 1 := by
    rw [← hp.2]
    exact Finset.single_le_sum (fun k _ => hp.1 k) (Finset.mem_univ j)
  have powerLe (j : Cell) (m : ℕ) : p j ^ m ≤ 1 := by
    simpa using pow_le_pow_left₀ (hp.1 j) (atMost j) m
  have factorLe : p i ^ n i ≤ p i := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero seen.ne'
    rw [hm, pow_succ]
    simpa using mul_le_mul_of_nonneg_right (powerLe i m) (hp.1 i)
  unfold likelihood
  rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i)]
  have restLe : (∏ j ∈ Finset.univ.erase i, p j ^ n j) ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ => pow_nonneg (hp.1 j) _) (fun j _ => powerLe j _)
  have smaller := mul_le_mul_of_nonneg_right restLe (pow_nonneg (hp.1 i) (n i))
  calc
    _ ≤ 1 * p i ^ n i := smaller
    _ ≤ p i := by simpa using factorLe

private theorem alphabetObserved_pos (n : Counts) (p : Law) (hp : law p)
    (positive : 0 < likelihood n p) (i : Cell) (seen : 0 < n i) : 0 < p i :=
  positive.trans_le (alphabetLikelihood_le_observed n p hp i seen)

private theorem alphabetPositiveLikelihood (n : Counts) (p : Law)
    (seen : ∀ i, 0 < n i → 0 < p i) : 0 < likelihood n p := by
  unfold likelihood
  apply Finset.prod_pos
  intro i _
  by_cases count : n i = 0
  · simp [count]
  · exact pow_pos (seen i (Nat.pos_of_ne_zero count)) _

private theorem alphabetLogLikelihood (n : Counts) (p : Law)
    (seen : ∀ i, 0 < n i → 0 < p i) :
    Real.log (likelihood n p) = ∑ i, (n i : ℝ) * Real.log (p i) := by
  unfold likelihood
  rw [Real.log_prod]
  · simp [Real.log_pow]
  · intro i _
    by_cases count : n i = 0
    · simp [count]
    · exact (pow_pos (seen i (Nat.pos_of_ne_zero count)) _).ne'

/-- Positive likelihood superlevels are convex along the affine segment of laws. -/
private theorem alphabetMix_retains (n : Counts) (p q : Law) (hp : law p) (hq : law q)
    (c : ℝ) (cpos : 0 < c) (left : c < likelihood n p) (right : c < likelihood n q)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : c < likelihood n (alphabetMix p q t) := by
  let r := alphabetMix p q t
  have pPos := alphabetObserved_pos n p hp (cpos.trans left)
  have qPos := alphabetObserved_pos n q hq (cpos.trans right)
  have rPos (i : Cell) (seen : 0 < n i) : 0 < r i :=
    alphabetInterpolate_gt ht (pPos i seen) (qPos i seen)
  have lp := alphabetLogLikelihood n p pPos
  have lq := alphabetLogLikelihood n q qPos
  have lr := alphabetLogLikelihood n r rPos
  have convexLog :
      alphabetInterpolate t (Real.log (likelihood n p)) (Real.log (likelihood n q))
        ≤ Real.log (likelihood n r) := by
    rw [lp, lq, lr]
    simp only [alphabetInterpolate, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    by_cases count : n i = 0
    · simp [count]
    · have logConcave := strictConcaveOn_log_Ioi.concaveOn.2
        (show p i ∈ Ioi (0 : ℝ) from pPos i (Nat.pos_of_ne_zero count))
        (show q i ∈ Ioi (0 : ℝ) from qPos i (Nat.pos_of_ne_zero count))
        (sub_nonneg.mpr ht.2) ht.1 (show 1 - t + t = 1 by ring)
      change (1 - t) * Real.log (p i) + t * Real.log (q i) ≤ Real.log (r i) at logConcave
      have multiplied := mul_le_mul_of_nonneg_left logConcave (Nat.cast_nonneg (n i) : (0:ℝ) ≤ n i)
      calc
        _ = (n i : ℝ) * ((1 - t) * Real.log (p i) + t * Real.log (q i)) := by ring
        _ ≤ _ := multiplied
  have logPast := (alphabetInterpolate_gt ht (Real.log_lt_log cpos left)
    (Real.log_lt_log cpos right)).trans_le convexLog
  exact (Real.log_lt_log_iff cpos (alphabetPositiveLikelihood n r rPos)).1 logPast

private theorem alphabetMix_matches (p q : Law) (t : ℝ) (i : Taxon) :
    «matches» (alphabetMix p q t) i =
      alphabetInterpolate t («matches» p i) («matches» q i) := by
  simp [«matches», alphabetMix, alphabetInterpolate]
  ring

private theorem alphabetReal_reconstruct (p : Law) (pTotal : ∑ i, p i = 1) (o : Taxon)
    (u H D : ℝ) (uLt : u < 1) (d : u < D) (order : D < H) (last : H < 1)
    (pairs : ∀ i, «matches» p i = if i = o then H else D)
    (J : response H D u = p 4) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧ probs o u a b = p := by
  let a := Real.sqrt ((D-u)/(1-u))
  let b := Real.sqrt ((H-u)/(1-u))
  have den : 0 < 1-u := sub_pos.mpr uLt
  have da : 0 < (D-u)/(1-u) := div_pos (sub_pos.mpr d) den
  have db : 0 < (H-u)/(1-u) := div_pos (sub_pos.mpr (d.trans order)) den
  have ab : a < b := Real.sqrt_lt_sqrt da.le
    (div_lt_div_of_pos_right (sub_lt_sub_right order u) den)
  have b1 : b < 1 := by
    have hh : (H-u)/(1-u) < 1 := (div_lt_one den).2 (by linarith)
    simpa using Real.sqrt_lt_sqrt db.le hh
  have pairAt (P : ℝ) (uP : u < P) : pairMatch u (Real.sqrt ((P-u)/(1-u))) = P := by
    unfold pairMatch
    rw [Real.sq_sqrt (div_nonneg (sub_nonneg.mpr uP.le) den.le)]
    field_simp [den.ne']
    ring
  refine ⟨a, b, Real.sqrt_pos.mpr da, ab, b1, ?_⟩
  have mapH : pairMatch u b = H := pairAt H (d.trans order)
  have mapD : pairMatch u a = D := pairAt D d
  apply reconstruct_cells _ _ (normalization _ _ _ _) pTotal
  · have expansion := response_actual u a b uLt (Real.sqrt_nonneg _)
    rw [mapH, mapD] at expansion
    change triple u (pairMatch u b) (pairMatch u a) b = p 4
    rw [mapH, mapD]
    exact expansion.symm.trans J
  · intro i
    rw [match_cells, mapH, mapD, pairs i]

private theorem alphabetTail_list (P : ℕ → Prop) (N : ℕ)
    (interval : ∀ a b s : ℕ, N ≤ a → a < s → s < b → P a → P b → P s) :
    ∃ I : List NatInterval, ∀ s, P s ↔ ∃ J ∈ I, J.mem s := by
  have finitePrefix (M : ℕ) :
      ∃ I : List NatInterval, ∀ s, (s < M ∧ P s) ↔ ∃ J ∈ I, J.mem s := by
    let selected := (List.range M).filter (fun i => decide (P i))
    let singleton : ℕ → NatInterval := fun i => ⟨i, some i⟩
    refine ⟨selected.map singleton, fun s => ?_⟩
    constructor
    · rintro ⟨bound, valid⟩
      have mem : s ∈ selected := by simp [selected, List.mem_range.mpr bound, valid]
      exact ⟨singleton s, List.mem_map.mpr ⟨s, mem, rfl⟩, le_rfl, le_rfl⟩
    · rintro ⟨J, hJ, lower, upper⟩
      obtain ⟨i, mem, rfl⟩ := List.mem_map.mp hJ
      have eq : s = i := Nat.le_antisymm upper lower
      subst s
      simpa [selected, List.mem_range] using mem
  by_cases bounded : ∃ M : ℕ, ∀ k, P k → k < M
  · obtain ⟨M, bound⟩ := bounded
    obtain ⟨I, rep⟩ := finitePrefix M
    exact ⟨I, fun s => (and_iff_right_of_imp (bound s)).symm.trans (rep s)⟩
  · have witness (M : ℕ) : ∃ a, M ≤ a ∧ P a := by
      by_contra unavailable
      apply bounded
      refine ⟨M, fun k hk => ?_⟩
      exact lt_of_not_ge (fun above => unavailable ⟨k, above, hk⟩)
    obtain ⟨a, above, good⟩ := witness N
    obtain ⟨I, rep⟩ := finitePrefix a
    have future (s : ℕ) (le : a ≤ s) : P s := by
      rcases le.eq_or_lt with rfl | lt
      · exact good
      obtain ⟨b, bound, h⟩ := witness (s + 1)
      exact interval a b s above lt (by omega) good h
    let tail : NatInterval := ⟨a, none⟩
    refine ⟨tail :: I, fun s => ?_⟩
    constructor
    · intro valid
      by_cases le : a ≤ s
      · exact ⟨tail, by simp, le, trivial⟩
      · obtain ⟨J, hJ, contains⟩ := (rep s).mp ⟨lt_of_not_ge le, valid⟩
        exact ⟨J, List.mem_cons_of_mem _ hJ, contains⟩
    · rintro ⟨J, hJ, contains⟩
      rcases List.mem_cons.mp hJ with rfl | hJ
      · exact future s contains.1
      · exact ((rep s).mpr ⟨J, hJ, contains⟩).2

private theorem alphabetPredictive_pos (n : Counts) : 0 < predictive n := by
  unfold predictive
  apply div_pos
  · exact_mod_cast mul_pos (by decide : 0 < (24 : ℕ))
      (Finset.prod_pos fun i _ => Nat.factorial_pos (n i))
  · exact_mod_cast Nat.factorial_pos ((∑ i, n i) + 4)

private theorem alphabetInv_lt {a b : ℕ} (aPos : 0 < a) (lt : a < b) :
    (b : ℝ)⁻¹ < (a : ℝ)⁻¹ := by
  have aReal : (0 : ℝ) < a := by exact_mod_cast aPos
  have real : (a : ℝ) < b := by exact_mod_cast lt
  exact (inv_lt_inv₀ (aReal.trans real) aReal).2 real

private theorem alphabetOdd_for_cell (i : Cell) (h0 : i ≠ 0) (h4 : i ≠ 4) :
    ∃ t : Taxon, oddCell t = i := by
  fin_cases i
  · exact False.elim (h0 rfl)
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact False.elim (h4 rfl)

private theorem alphabetAffected_le (x : Param) (good : x.good) (i : Cell)
    (h0 : i ≠ 0) (ho : i ≠ oddCell x.o) :
    x.p i ≤ pairMatch ((x.s : ℝ)⁻¹) x.a := by
  let D := pairMatch ((x.s : ℝ)⁻¹) x.a
  have lawX := model_law x good
  have witness : ∃ t : Taxon, t ≠ x.o := by
    by_cases eq : (0 : Taxon) = x.o
    · exact ⟨1, by rw [← eq]; decide⟩
    · exact ⟨0, eq⟩
  obtain ⟨t, ne⟩ := witness
  have cross (j : Taxon) (diff : j ≠ x.o) : x.p (oddCell j) + x.p 4 = D := by
    simpa [Param.p, D, diff, «matches»] using match_cells x.o j (x.s : ℝ)⁻¹ x.a x.b
  by_cases h4 : i = 4
  · subst i
    linarith [cross t ne, lawX.1 (oddCell t)]
  · obtain ⟨j, rfl⟩ := alphabetOdd_for_cell i h0 h4
    have diff : j ≠ x.o := fun eq => ho (congrArg oddCell eq)
    linarith [cross j diff, lawX.1 4]

/-- Between two reciprocal values below the likelihood cutoff, interpolation of
retained laws keeps the designated pair matches and crosses the response surface. -/
private theorem alphabetSmall_between (n : Counts) (alpha : ℝ) (o : Taxon) (cPos : 0 < alpha * predictive n)
    (seen : ∃ i : Cell, i ≠ 0 ∧ i ≠ oddCell o ∧ 0 < n i)
    (a s b : ℕ) (leftOrder : a < s) (rightOrder : s < b)
    (small : (a : ℝ)⁻¹ < alpha * predictive n)
    (left : projected n alpha o a) (right : projected n alpha o b) :
    projected n alpha o s := by
  obtain ⟨hs1, a1, b1, a1Pos, ab1, b1lt, ret1⟩ := left
  obtain ⟨hs0, a0, b0, a0Pos, ab0, b0lt, ret0⟩ := right
  let x0 : Param := ⟨o, b, a0, b0⟩
  let x1 : Param := ⟨o, a, a1, b1⟩
  have good0 : x0.good := ⟨hs0, a0Pos, ab0, b0lt⟩
  have good1 : x1.good := ⟨hs1, a1Pos, ab1, b1lt⟩
  let u0 : ℝ := (b : ℝ)⁻¹
  let u1 : ℝ := (a : ℝ)⁻¹
  let u : ℝ := (s : ℝ)⁻¹
  let H0 := pairMatch u0 b0
  let H1 := pairMatch u1 b1
  let D0 := pairMatch u0 a0
  let D1 := pairMatch u1 a1
  let p0 := x0.p
  let p1 := x1.p
  have law0 : law p0 := model_law x0 good0
  have law1 : law p1 := model_law x1 good1
  obtain ⟨u0Pos, u0Half, _, ord0, H0one⟩ :
      0 < u0 ∧ u0 ≤ 1/2 ∧ u0 < D0 ∧ D0 < H0 ∧ H0 < 1 := pop_bounds x0 good0
  obtain ⟨u1Pos, u1Half, _, ord1, H1one⟩ :
      0 < u1 ∧ u1 ≤ 1/2 ∧ u1 < D1 ∧ D1 < H1 ∧ H1 < 1 := pop_bounds x1 good1
  have uLow : u0 < u := alphabetInv_lt (by omega) rightOrder
  have uHigh : u < u1 := alphabetInv_lt (by omega) leftOrder
  have uPos : 0 < u := u0Pos.trans uLow
  have uHalf : u ≤ 1/2 := uHigh.le.trans u1Half
  have uLt : u < 1 := uHalf.trans_lt (by norm_num)
  obtain ⟨i, h0, ho, seen⟩ := seen
  have cmp0 : alpha * predictive n < D0 :=
    (show alpha * predictive n < likelihood n p0 from ret0).trans_le
      ((alphabetLikelihood_le_observed n p0 law0 i seen).trans
        (alphabetAffected_le x0 good0 i h0 ho))
  have cmp1 : alpha * predictive n < D1 :=
    (show alpha * predictive n < likelihood n p1 from ret1).trans_le
      ((alphabetLikelihood_le_observed n p1 law1 i seen).trans
        (alphabetAffected_le x1 good1 i h0 ho))
  let H (t : ℝ) := alphabetInterpolate t H0 H1
  let D (t : ℝ) := alphabetInterpolate t D0 D1
  let p (t : ℝ) := alphabetMix p0 p1 t
  let f (t : ℝ) := response (H t) (D t) u - p t 4
  have cont : Continuous f := by
    unfold f response triple H D p alphabetMix alphabetInterpolate
    fun_prop
  have mem (v d : ℝ) (vPos : 0 ≤ v) (vHalf : v ≤ 1/2) (vD : v ≤ d) :
      v ∈ Icc 0 (min d (1/2 : ℝ)) := ⟨vPos, le_min vD vHalf⟩
  have atZero : f 0 < 0 := by
    have h := response_decreases H0 D0 (cPos.trans cmp0) ord0.le H0one
      (mem u0 D0 u0Pos.le u0Half (uLow.trans (uHigh.trans (small.trans cmp0))).le)
      (mem u D0 uPos.le uHalf (uHigh.trans (small.trans cmp0)).le) uLow
    have eq0 : response H0 D0 u0 = p0 4 :=
      response_actual _ _ _ (u0Half.trans_lt (by norm_num)) (a0Pos.trans ab0).le
    have less := sub_neg.mpr (h.trans_eq eq0)
    simpa [f, H, D, p, alphabetMix, alphabetInterpolate] using less
  have atOne : 0 < f 1 := by
    have h := response_decreases H1 D1 (cPos.trans cmp1) ord1.le H1one
      (mem u D1 uPos.le uHalf (uHigh.trans (small.trans cmp1)).le)
      (mem u1 D1 u1Pos.le u1Half (small.trans cmp1).le) uHigh
    have eq1 : response H1 D1 u1 = p1 4 :=
      response_actual _ _ _ (u1Half.trans_lt (by norm_num)) (a1Pos.trans ab1).le
    have greater := sub_pos.mpr (eq1.symm.trans_lt h)
    simpa [f, H, D, p, alphabetMix, alphabetInterpolate] using greater
  obtain ⟨t, ht, root⟩ : 0 ∈ f '' Icc (0 : ℝ) 1 :=
    intermediate_value_Icc zero_le_one cont.continuousOn ⟨atZero.le, atOne.le⟩
  have lawT := alphabetMix_law p0 p1 law0 law1 t ht
  have pairs (i : Taxon) : «matches» (p t) i = if i = o then H t else D t := by
    change «matches» (alphabetMix p0 p1 t) i = _
    rw [alphabetMix_matches]
    change alphabetInterpolate t («matches» (probs o u0 a0 b0) i)
      («matches» (probs o u1 a1 b1) i) = _
    rw [match_cells, match_cells]
    by_cases caseI : i = o <;> simp [caseI, H, D, H0, H1, D0, D1]
  have midD : u < D t := (uHigh.trans small).trans (alphabetInterpolate_gt ht cmp0 cmp1)
  have midDH : D t < H t := alphabetInterpolate_order ht ord0 ord1
  have midH : H t < 1 := alphabetInterpolate_lt ht H0one H1one
  obtain ⟨aa, bb, apos, ab, bbelow, fit⟩ := alphabetReal_reconstruct (p t) lawT.2 o u (H t) (D t)
    uLt midD midDH midH pairs (sub_eq_zero.mp root)
  refine ⟨by omega, aa, bb, apos, ab, bbelow, ?_⟩
  change alpha * predictive n < likelihood n (probs o u aa bb)
  rw [fit]
  exact alphabetMix_retains n p0 p1 law0 law1 _ cPos ret0 ret1 t ht

private theorem alphabetZero_cell (o : Taxon) (u a b : ℝ) :
    probs o u a b 0 = 1 - pairMatch u b - 2 * pairMatch u a +
      2 * triple u (pairMatch u b) (pairMatch u a) b := rfl

private theorem alphabetSister_cell (o : Taxon) (u a b : ℝ) :
    probs o u a b (oddCell o) = pairMatch u b - triple u (pairMatch u b) (pairMatch u a) b := by
  have h := match_cells o o u a b
  rw [ite_eq_left rfl] at h
  change probs o u a b (oddCell o) + triple u (pairMatch u b) (pairMatch u a) b = pairMatch u b at h
  linarith

private theorem alphabetBoundary_cells (o : Taxon) (u b : ℝ) :
    probs o u 0 b 0 = (1 - 2 * u) * (1 - pairMatch u b) ∧
    probs o u 0 b (oddCell o) = (1 - u) * pairMatch u b := by
  rw [alphabetZero_cell, alphabetSister_cell]
  constructor <;> unfold pairMatch triple <;> ring

private theorem alphabetLikelihood_continuous (n : Counts) (o : Taxon) (u b : ℝ) :
    Continuous (fun a => likelihood n (probs o u a b)) := by
  unfold likelihood
  apply continuous_finsetProd
  intro i _
  apply Continuous.pow _ _
  fin_cases o <;> fin_cases i <;> simp [probs, pairMatch, triple] <;> fun_prop

/-- If the only observed cells are all-different and sister-odd, decreasing
the reciprocal alphabet size can only improve their optimal fit. -/
private theorem alphabetExceptional_up (n : Counts) (alpha : ℝ) (o : Taxon)
    (unaffected : ¬ ∃ i : Cell, i ≠ 0 ∧ i ≠ oddCell o ∧ 0 < n i)
    (a s : ℕ) (aLess : a < s) (left : projected n alpha o a) :
    projected n alpha o s := by
  obtain ⟨hs, aa, b, apos, ab, b1, ret⟩ := left
  let x : Param := ⟨o, a, aa, b⟩
  have good : x.good := ⟨hs, apos, ab, b1⟩
  let u : ℝ := (a : ℝ)⁻¹
  let v : ℝ := (s : ℝ)⁻¹
  let H := pairMatch u b
  let D := pairMatch u aa
  let A := 2 * u + (1 - 2 * u) * b
  obtain ⟨upos, uHalf, under, dH, H1⟩ : 0 < u ∧ u ≤ 1/2 ∧ u < D ∧ D < H ∧ H < 1 :=
    pop_bounds x good
  have bpos := apos.trans ab
  have vLow : v < u := alphabetInv_lt (by omega) aLess
  have vLt : v < 1 := by linarith
  let b' := Real.sqrt ((H-v)/(1-v))
  have ratioPos : 0 < (H-v)/(1-v) := div_pos (by linarith) (by linarith)
  have newPos : 0 < b' := Real.sqrt_pos.mpr ratioPos
  have newOne : b' < 1 := by
    have less : (H-v)/(1-v) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    simpa [b'] using Real.sqrt_lt_sqrt ratioPos.le less
  have pair : pairMatch v b' = H := by
    unfold pairMatch b'
    rw [Real.sq_sqrt ratioPos.le]
    field_simp [(show 1 - v ≠ 0 by linarith)]
    ring
  have Apos : 0 ≤ A := by
    have h : 0 ≤ (1 - 2 * u) * b := mul_nonneg (by linarith) bpos.le
    dsimp [A]
    linarith
  have Aone : A ≤ 1 := by
    have h := mul_nonneg (show 0 ≤ 1 - 2 * u by linarith) (sub_nonneg.mpr b1.le)
    dsimp [A]
    nlinarith
  have boundary0 : probs o v 0 b' 0 = (1 - 2 * v) * (1 - H) := by
    rw [(alphabetBoundary_cells o v b').1, pair]
  have boundaryS : probs o v 0 b' (oddCell o) = (1 - v) * H := by
    rw [(alphabetBoundary_cells o v b').2, pair]
  have grows0 : x.p 0 ≤ probs o v 0 b' 0 := by
    have first : x.p 0 = (1 - 2 * u) * (1 - H) - 2 * (D - u) * (1 - A) := by
      change probs o u aa b 0 = _
      rw [alphabetZero_cell]
      change 1 - H - 2 * D + 2 * triple u H D b = _
      unfold triple A
      ring
    rw [first, boundary0]
    have removal := mul_nonneg (show 0 ≤ 2 * (D - u) by linarith) (sub_nonneg.mpr Aone)
    have grow := mul_le_mul_of_nonneg_right (show 1 - 2 * u ≤ 1 - 2 * v by linarith)
      (sub_nonneg.mpr H1.le)
    linarith
  have growsS : x.p (oddCell o) ≤ probs o v 0 b' (oddCell o) := by
    have sister : x.p (oddCell o) = (1 - u) * H - (D - u) * A := by
      change probs o u aa b (oddCell o) = _
      rw [alphabetSister_cell]
      change H - triple u H D b = _
      unfold triple A
      ring
    rw [sister, boundaryS]
    have removal := mul_nonneg (sub_nonneg.mpr under.le) Apos
    have grow := mul_le_mul_of_nonneg_right (show 1 - u ≤ 1 - v by linarith)
      (show 0 ≤ H by linarith)
    linarith
  have retainedBoundary : alpha * predictive n < likelihood n (probs o v 0 b') := by
    apply (show alpha * predictive n < likelihood n x.p from ret).trans_le
    unfold likelihood
    have nn := (model_law x good).1
    apply Finset.prod_le_prod₀ (fun i _ => pow_nonneg (nn i) _)
    intro i _
    by_cases eq0 : i = 0
    · subst i
      exact pow_le_pow_left₀ (nn 0) grows0 _
    by_cases eqS : i = oddCell o
    · subst i
      exact pow_le_pow_left₀ (nn _) growsS _
    have noCount : n i = 0 :=
      Nat.eq_zero_of_not_pos (fun h => unaffected ⟨i, eq0, eqS, h⟩)
    simp [noCount]
  have event := (continuous_const (y := alpha * predictive n)).continuousAt.eventually_lt
    (alphabetLikelihood_continuous n o v b').continuousAt retainedBoundary
  obtain ⟨delta, deltaPos, near⟩ := Metric.eventually_nhds_iff.mp event
  let next := min delta b' / 2
  have nextPos : 0 < next := by dsimp [next]; positivity
  have nextSmall : next < delta := by
    have := min_le_left delta b'
    dsimp [next]
    linarith
  have nextLess : next < b' := by
    have := min_le_right delta b'
    dsimp [next]
    linarith
  refine ⟨by omega, next, b', nextPos, nextLess, newOne, ?_⟩
  exact near (y := next) (by simpa [Real.dist_eq, abs_of_pos nextPos] using nextSmall)

/-- The small-reciprocal tail of the retained alphabet sizes is an interval.
A bounded prefix is represented by a finite list of singleton intervals. -/
theorem alphabet_projection (n : Counts) (alpha : ℚ) (ha : 0<alpha ∧ alpha<1) (o : Taxon) :
    ∃ I : List NatInterval, ∀ s, projected n alpha o s ↔ ∃ J∈I,J.mem s := by
  let c := (alpha : ℝ) * predictive n
  have alphapos : 0 < (alpha : ℝ) := by exact_mod_cast ha.1
  have cPos : 0 < c := mul_pos alphapos (alphabetPredictive_pos n)
  by_cases affected : ∃ i : Cell, i ≠ 0 ∧ i ≠ oddCell o ∧ 0 < n i
  · obtain ⟨N, large⟩ := exists_nat_gt (max (2 : ℝ) c⁻¹)
    have Npos : 0 < (N : ℝ) := by linarith [le_max_left (2 : ℝ) c⁻¹]
    have smallN : (N : ℝ)⁻¹ < c := by
      have gtInv : c⁻¹ < (N : ℝ) := (le_max_right (2 : ℝ) c⁻¹).trans_lt large
      simpa using (inv_lt_inv₀ Npos (inv_pos.mpr cPos)).mpr gtInv
    apply alphabetTail_list _ N
    intro a b s lower leftOrder rightOrder left right
    have realLower : (N : ℝ) ≤ a := by exact_mod_cast lower
    have below := (inv_le_inv₀ (Npos.trans_le realLower) Npos).2 realLower
    exact alphabetSmall_between n _ o cPos affected a s b leftOrder rightOrder
      (below.trans_lt smallN) left right
  · apply alphabetTail_list _ 0
    intro a b s _ leftOrder _ left _
    exact alphabetExceptional_up n _ o affected a s leftOrder left


private theorem empirical_product_max {ι : Type*} [Fintype ι]
    (n : ι → ℕ) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (hs : ∑ i, r i = 1)
    (hn : 0 < ∑ i, n i) :
    (∏ i, r i ^ n i) ≤ ∏ i, ((n i : ℝ) / (∑ j, n j)) ^ n i := by
  let N : ℝ := ((∑ i, n i) : ℕ)
  let q (i : ι) : ℝ := n i / N
  change (∏ i, r i ^ n i) ≤ ∏ i, q i ^ n i
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast hn
  have qsum : ∑ i, q i = 1 := by
    unfold q
    rw [← Finset.sum_div]
    rw [← Nat.cast_sum]
    exact div_self hN.ne'
  have qpow (i : ι) : 0 < q i ^ n i := by
    by_cases zero : n i = 0
    · simp [zero]
    · exact pow_pos (div_pos (by exact_mod_cast Nat.pos_of_ne_zero zero) hN) _
  have qprod : 0 < (∏ i, q i ^ n i) := Finset.prod_pos (fun i _ => qpow i)
  have rprod : 0 ≤ (∏ i, r i ^ n i) := Finset.prod_nonneg (fun i _ => pow_nonneg (hr i) _)
  rcases rprod.eq_or_lt with rzero | rpos
  · rw [← rzero]
    exact qprod.le
  have rpow (i : ι) : r i ^ n i ≠ 0 := fun z =>
    rpos.ne' (Finset.prod_eq_zero (Finset.mem_univ i) z)
  have term (i : ι) :
      (n i : ℝ) * Real.log (r i) - (n i : ℝ) * Real.log (q i) ≤ N * (r i - q i) := by
    by_cases zero : n i = 0
    · simp [q, zero, mul_nonneg hN.le (hr i)]
    have qpos : 0 < q i := div_pos (by exact_mod_cast Nat.pos_of_ne_zero zero) hN
    have ri : 0 < r i := by
      refine (hr i).lt_of_ne ?_
      intro eq
      exact rpow i (by simp [← eq, zero])
    have leLog := Real.log_le_sub_one_of_pos (div_pos ri qpos)
    have weight : (n i : ℝ) = N * q i := by
      unfold q
      field_simp
    calc
      (n i : ℝ) * Real.log (r i) - (n i : ℝ) * Real.log (q i) =
          (n i : ℝ) * Real.log (r i / q i) := by
        rw [Real.log_div ri.ne' qpos.ne', mul_sub]
      _ ≤ (n i : ℝ) * (r i / q i - 1) := mul_le_mul_of_nonneg_left leLog (Nat.cast_nonneg _)
      _ = N * (r i - q i) := by rw [weight]; field_simp
  have log_le : Real.log (∏ i, r i ^ n i) ≤ Real.log (∏ i, q i ^ n i) := by
    rw [Real.log_prod (fun i _ => rpow i), Real.log_prod (fun i _ => (qpow i).ne')]
    simp_rw [Real.log_pow]
    apply sub_nonpos.mp
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i, N * (r i - q i) := Finset.sum_le_sum (fun i _ => term i)
      _ = 0 := by rw [← Finset.mul_sum, Finset.sum_sub_distrib, qsum, hs, sub_self, mul_zero]
  by_contra! wrong
  exact (not_lt_of_ge log_le) (Real.strictMonoOn_log qprod rpos wrong)

private theorem paired_product_max (n0 n1 n2 n3 n4 : ℕ) (p0 p1 u p4 : ℝ)
    (h0 : 0 ≤ p0) (h1 : 0 ≤ p1) (hu : 0 ≤ u) (h4 : 0 ≤ p4)
    (hs : p0 + p1 + (u + u) + p4 = 1) (hn : 0 < n0 + n1 + (n2 + n3) + n4) :
    p0 ^ n0 * p1 ^ n1 * u ^ n2 * u ^ n3 * p4 ^ n4 ≤
      ((n0 : ℝ) / ((n0+n1+(n2+n3)+n4 : ℕ):ℝ)) ^ n0 *
      ((n1 : ℝ) / ((n0+n1+(n2+n3)+n4 : ℕ):ℝ)) ^ n1 *
      (((n2+n3 : ℕ):ℝ) / (2 * ((n0+n1+(n2+n3)+n4 : ℕ):ℝ))) ^ n2 *
      (((n2+n3 : ℕ):ℝ) / (2 * ((n0+n1+(n2+n3)+n4 : ℕ):ℝ))) ^ n3 *
      ((n4 : ℝ) / ((n0+n1+(n2+n3)+n4 : ℕ):ℝ)) ^ n4 := by
  let n : Fin 4 → ℕ := ![n0,n1,n2+n3,n4]
  let p : Fin 4 → ℝ := ![p0,p1,u+u,p4]
  have positive (i : Fin 4) : 0 ≤ p i := by
    fin_cases i <;> simp [p, h0, h1, h4, add_nonneg hu hu]
  have grouping : (∑ i, n i) = n0+n1+(n2+n3)+n4 := by
    simp [Fin.sum_univ_succ, n]
    omega
  have total : ∑ i, p i = 1 := by
    simp [Fin.sum_univ_succ, p]
    linarith
  let N : ℝ := ((n0+n1+(n2+n3)+n4 : ℕ) : ℝ)
  have cap := empirical_product_max n p positive total (grouping ▸ hn)
  rw [grouping] at cap
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one] at cap
  change p0^n0 * (p1^n1 * ((u+u)^(n2+n3) * p4^n4)) ≤
    ((n0:ℝ)/N)^n0 * (((n1:ℝ)/N)^n1 * ((((n2+n3:ℕ):ℝ)/N)^(n2+n3) * ((n4:ℝ)/N)^n4)) at cap
  have scaled := div_le_div_of_nonneg_right cap (show 0 ≤ (2:ℝ)^(n2+n3) by positivity)
  change _ ≤ ((n0:ℝ)/N)^n0 * ((n1:ℝ)/N)^n1 *
    ((((n2+n3:ℕ):ℝ)/(2*N))^n2) * ((((n2+n3:ℕ):ℝ)/(2*N))^n3) * ((n4:ℝ)/N)^n4
  have cancelLeft : (u + u) ^ (n2 + n3) / (2 : ℝ) ^ (n2 + n3) = u^n2 * u^n3 := by
    rw [← div_pow, show (u+u)/2 = u by ring, pow_add]
  have cancelRight :
      ((((n2+n3:ℕ):ℝ)/N)^(n2+n3)) / (2:ℝ)^(n2+n3) =
        ((((n2+n3:ℕ):ℝ)/(2*N))^n2) * ((((n2+n3:ℕ):ℝ)/(2*N))^n3) := by
    rw [← div_pow, div_div, mul_comm N 2, pow_add]
  convert scaled using 1
  · calc
      _ = p0^n0 * (p1^n1 * ((u^n2 * u^n3) * p4^n4)) := by ring
      _ = _ := by
        rw [← cancelLeft]
        ring
  · calc
      _ = ((n0:ℝ)/N)^n0 * (((n1:ℝ)/N)^n1 *
          ((((((n2+n3:ℕ):ℝ)/N)^(n2+n3)) / (2:ℝ)^(n2+n3)) * ((n4:ℝ)/N)^n4)) := by
        rw [cancelRight]
        ring
      _ = _ := by ring

theorem pooled_upper (n : Counts) (Npos : 0<∑ i,n i) (o : Taxon) (p : Law) (hp : law p)
    (symm : ∀ i j,i≠o → j≠o → p (oddCell i)=p (oddCell j)) :
    likelihood n p ≤ likelihood n (pooled n o) := by
  have nsum : ∑ i, n i = n 0 + n 1 + n 2 + n 3 + n 4 := by
    simp [Fin.sum_univ_succ, Nat.add_assoc]
  have psum : p 0 + p 1 + p 2 + p 3 + p 4 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hp.2
  fin_cases o
  · have eq : p 2 = p 3 :=
      symm (1:Taxon) (2:Taxon) (by decide) (by decide)
    have hsum : p 0 + p 1 + (p 2 + p 2) + p 4 = 1 := by
      linarith
    have total : (∑ i, n i) = n 0 + n 1 + (n 2 + n 3) + n 4 := by
      rw [nsum]
      omega
    have cap := paired_product_max (n 0) (n 1) (n 2) (n 3) (n 4)
      (p 0) (p 1) (p 2) (p 4) (hp.1 _) (hp.1 _) (hp.1 _) (hp.1 _) hsum (total ▸ Npos)
    convert cap using 1
    · simp [likelihood, Fin.prod_univ_succ, ← eq]
      ring
    · simp [likelihood, Fin.prod_univ_succ, pooled, empirical, oddCell, Fin.sum_univ_succ, total]
      ring
  · have eq : p 1 = p 3 :=
      symm (0:Taxon) (2:Taxon) (by decide) (by decide)
    have hsum : p 0 + p 2 + (p 1 + p 1) + p 4 = 1 := by
      linarith
    have total : (∑ i, n i) = n 0 + n 2 + (n 1 + n 3) + n 4 := by
      rw [nsum]
      omega
    have cap := paired_product_max (n 0) (n 2) (n 1) (n 3) (n 4)
      (p 0) (p 2) (p 1) (p 4) (hp.1 _) (hp.1 _) (hp.1 _) (hp.1 _) hsum (total ▸ Npos)
    convert cap using 1
    · simp [likelihood, Fin.prod_univ_succ, ← eq]
      ring
    · simp [likelihood, Fin.prod_univ_succ, pooled, empirical, oddCell, Fin.sum_univ_succ, total]
      ring
  · have eq : p 1 = p 2 :=
      symm (0:Taxon) (1:Taxon) (by decide) (by decide)
    have hsum : p 0 + p 3 + (p 1 + p 1) + p 4 = 1 := by
      linarith
    have total : (∑ i, n i) = n 0 + n 3 + (n 1 + n 2) + n 4 := by
      rw [nsum]
      omega
    have cap := paired_product_max (n 0) (n 3) (n 1) (n 2) (n 4)
      (p 0) (p 3) (p 1) (p 4) (hp.1 _) (hp.1 _) (hp.1 _) (hp.1 _) hsum (total ▸ Npos)
    convert cap using 1
    · simp [likelihood, Fin.prod_univ_succ, ← eq]
      ring
    · simp [likelihood, Fin.prod_univ_succ, pooled, empirical, oddCell, Fin.sum_univ_succ, total]
      ring

theorem pooled_excludes (n : Counts) (o : Taxon) (alpha : ℝ) (p : Law)
    (cap : likelihood n p ≤ likelihood n (pooled n o)) (exclude : ¬retain n alpha (pooled n o)) :
    ¬retain n alpha p := by
  unfold retain at *; exact fun h => exclude (lt_of_lt_of_le h cap)

private def changeSplit (n : Counts) (m k : ℕ) : Counts := ![n 0,n 1,k,m-k,n 4]

private theorem mass_changeSplit (n : Counts) (p : Law) (symm : p 2 = p 3)
    (m k : ℕ) (hk : k ≤ m) :
    typeMass (changeSplit n m k) p =
      typeMass (changeSplit n m 0) p * (m.choose k : ℝ) := by
  have add : k + (m-k) = m := Nat.add_sub_of_le hk
  have total : (∑ i, changeSplit n m k i) = ∑ i, changeSplit n m 0 i := by
    simp [changeSplit, Fin.sum_univ_succ]
    omega
  have probs : likelihood (changeSplit n m k) p = likelihood (changeSplit n m 0) p := by
    unfold likelihood
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
    change p 0^(n 0) * (p 1^(n 1) * (p 2^k * (p 3^(m-k) * p 4^(n 4)))) =
      p 0^(n 0) * (p 1^(n 1) * (p 2^0 * (p 3^(m-0) * p 4^(n 4))))
    rw [symm, pow_zero, one_mul, Nat.sub_zero, ← mul_assoc (p 3^k), ← pow_add, add]
  have factorial :
      (∏ i, ((changeSplit n m 0 i).factorial:ℝ)) =
        (∏ i, ((changeSplit n m k i).factorial:ℝ)) * (m.choose k : ℝ) := by
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
    change ((n 0).factorial:ℝ) * (((n 1).factorial:ℝ) *
      ((Nat.factorial 0:ℝ) * (((m-0).factorial:ℝ) * ((n 4).factorial:ℝ)))) =
      ((n 0).factorial:ℝ) * (((n 1).factorial:ℝ) * ((k.factorial:ℝ) *
        (((m-k).factorial:ℝ) * ((n 4).factorial:ℝ)))) * (m.choose k:ℝ)
    simp only [Nat.sub_zero, Nat.factorial_zero, Nat.cast_one, one_mul]
    have choice : (m.choose k : ℝ) * (k.factorial : ℝ) * ((m-k).factorial : ℝ) =
        (m.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
    rw [←choice]
    ring
  unfold typeMass
  rw [total, probs, factorial]
  have pos : (0:ℝ) < m.choose k := by exact_mod_cast Nat.choose_pos hk
  field_simp [pos.ne', show (0:ℝ) < ∏ i, ((changeSplit n m k i).factorial:ℝ) by positivity]

private abbrev GridPoint (N : ℕ) := Cell → Fin (N+1)

private def gridCounts {N : ℕ} (v : GridPoint N) : Counts := fun i => (v i).val

private def moveSplit {N m k : ℕ} (hm : m ≤ N) (hk : k ≤ m) (v : GridPoint N) : GridPoint N :=
  ![v 0, v 1, ⟨k, by omega⟩, ⟨m-k, by omega⟩, v 4]

private theorem move_counts {N m k : ℕ} (hm : m ≤ N) (hk : k ≤ m) (v : GridPoint N) :
    gridCounts (moveSplit hm hk v) = changeSplit (gridCounts v) m k := by
  funext i
  fin_cases i <;> rfl

private theorem move_grid {N m k : ℕ} (hm : m ≤ N) (hk : k ≤ m) (v : GridPoint N)
    (mem : v ∈ typeGrid N) (hsum : (v 2).val + (v 3).val = m) :
    moveSplit hm hk v ∈ typeGrid N := by
  have old : ∑ i, (v i).val = N := (Finset.mem_filter.mp mem).2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  change ∑ i, gridCounts (moveSplit hm hk v) i = N
  rw [move_counts]
  simp only [changeSplit, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at old ⊢
  change (v 0).val + ((v 1).val + ((v 2).val + ((v 3).val + (v 4).val))) = N at old
  change (v 0).val + ((v 1).val + (k + ((m-k) + (v 4).val))) = N
  omega

private theorem move_round_trip {N m j k : ℕ} (hm : m ≤ N) (hj : j ≤ m) (hk : k ≤ m)
    (v : GridPoint N) (hsum : (v 2).val + (v 3).val = m) (rank : (v 2).val = j) :
    moveSplit hm hj (moveSplit hm hk v) = v := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · exact Fin.ext rank.symm
  · apply Fin.ext
    change m-j = (v 3).val
    omega
  · rfl

private theorem grid_pooled_le {N : ℕ} (v : GridPoint N) (h : v ∈ typeGrid N) :
    (v 2).val + (v 3).val ≤ N := by
  have sum : ∑ i, (v i).val = N := (Finset.mem_filter.mp h).2
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at sum
  change (v 0).val + ((v 1).val + ((v 2).val + ((v 3).val + (v 4).val))) = N at sum
  omega

theorem conditional_split (p : Law) (hp : law p) (symm : p 2=p 3) (N m k : ℕ) :
    countEvent N p (fun n => n 2+n 3=m ∧ n 2=k)=
    countEvent N p (fun n => n 2+n 3=m)*fairMass m k := by
  classical
  -- The identity follows from the multinomial weights.
  clear hp
  by_cases hm : m ≤ N
  · let F (j : ℕ) := (typeGrid N).filter (fun v => (v 2).val + (v 3).val = m ∧ (v 2).val = j)
    let S (j : ℕ) := ∑ v ∈ F j, typeMass (gridCounts v) p
    have event (j : ℕ) : countEvent N p (fun n => n 2+n 3=m ∧ n 2=j) = S j := by
      unfold S F
      rw [Finset.sum_filter]
      rfl
    have slice (j : ℕ) (hj : j ≤ m) : S j = S 0 * (m.choose j : ℝ) := by
      let z : 0 ≤ m := Nat.zero_le _
      dsimp [S]
      rw [Finset.sum_mul]
      refine Finset.sum_bij (fun v _ => moveSplit hm z v) ?_ ?_ ?_ ?_
      · intro v mem
        obtain ⟨grid, hsum, _⟩ := Finset.mem_filter.mp mem
        apply Finset.mem_filter.mpr
        refine ⟨move_grid hm z v grid hsum, ?_⟩
        change 0 + (m-0) = m ∧ 0 = 0
        simp
      · intro v hv w hw eq
        obtain ⟨_, vsum, vj⟩ := Finset.mem_filter.mp hv
        obtain ⟨_, wsum, wj⟩ := Finset.mem_filter.mp hw
        exact (move_round_trip hm hj z v vsum vj).symm.trans
          ((congrArg (moveSplit hm hj) eq).trans (move_round_trip hm hj z w wsum wj))
      · intro v hv
        obtain ⟨grid, hsum, index⟩ := Finset.mem_filter.mp hv
        refine ⟨moveSplit hm hj v, ?_, move_round_trip hm z hj v hsum index⟩
        apply Finset.mem_filter.mpr
        refine ⟨move_grid hm hj v grid hsum, ?_⟩
        change j + (m-j) = m ∧ j = j
        exact ⟨Nat.add_sub_of_le hj, rfl⟩
      · intro v hv
        obtain ⟨_, hsum, index⟩ := Finset.mem_filter.mp hv
        rw [move_counts]
        have same : changeSplit (gridCounts v) m j = gridCounts v := by
          funext i
          fin_cases i
          · rfl
          · rfl
          · exact index.symm
          · change m-j = (v 3).val
            omega
          · rfl
        exact same ▸ mass_changeSplit (gridCounts v) p symm m j hj
    have regroup :
        countEvent N p (fun n => n 2+n 3=m) = ∑ j ∈ Finset.range (m+1), S j := by
      unfold countEvent S F
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      by_cases pool : (v 2).val + (v 3).val = m
      · rw [ite_eq_left pool, Finset.sum_eq_single (v 2).val]
        · simp [pool]
          rfl
        · intro j _ different
          simp [pool, Ne.symm different]
        · intro outside
          exact (outside (Finset.mem_range.mpr (by omega))).elim
      · simp [pool]
    have sumChoose :
        ∑ j ∈ Finset.range (m+1), (m.choose j : ℝ) = (2:ℝ)^m := by
      exact_mod_cast Nat.sum_range_choose m
    have poolMass : countEvent N p (fun n => n 2+n 3=m) = S 0 * (2:ℝ)^m := calc
      _ = ∑ j ∈ Finset.range (m+1), S j := regroup
      _ = ∑ j ∈ Finset.range (m+1), (S 0 * (m.choose j : ℝ)) :=
        Finset.sum_congr rfl (fun j mem => slice j (by have := Finset.mem_range.mp mem; omega))
      _ = _ := by rw [← Finset.mul_sum, sumChoose]
    rw [event, poolMass, fairMass]
    by_cases hk : k ≤ m
    · rw [slice k hk]
      field_simp
    · have empty : F k = ∅ := Finset.eq_empty_iff_forall_notMem.2 (by
        intro v mem
        have h := (Finset.mem_filter.mp mem).2
        omega)
      simp [S, empty, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)]
  · have impossible (v : GridPoint N) (h : v ∈ typeGrid N) : (v 2).val + (v 3).val ≠ m :=
      fun eq => hm (eq ▸ grid_pooled_le v h)
    have zero : countEvent N p (fun n => n 2+n 3=m) = 0 := by
      apply Finset.sum_eq_zero
      intro v h
      simp [impossible v h]
    rw [zero, zero_mul]
    apply Finset.sum_eq_zero
    intro v h
    simp [impossible v h]

theorem exact_tail_level (m : ℕ) (alpha : ℝ) (ha : 0<alpha ∧ alpha<1) :
    (∑ k∈Finset.range (m+1), if twoSided m k ≤ alpha then fairMass m k else 0) ≤ alpha := by
  classical
  let indices := Finset.range (m+1)
  let rejected := indices.filter (fun k => twoSided m k ≤ alpha)
  let extreme (k : ℕ) := min k (m-k)
  have nonneg (k : ℕ) : 0 ≤ fairMass m k := by unfold fairMass; positivity
  by_cases empty : rejected.Nonempty
  · have levels : (rejected.image extreme).Nonempty := empty.image _
    let last := (rejected.image extreme).max' levels
    obtain ⟨witness, win, eq⟩ := Finset.mem_image.mp (Finset.max'_mem _ levels)
    have cap : 2 * (∑ j ∈ Finset.range (last+1), fairMass m j) ≤ alpha := by
      have rejectedW := (Finset.mem_filter.mp win).2
      rw [twoSided, min_le_iff] at rejectedW
      rcases rejectedW with impossible | valid
      · exact (ha.2.not_ge impossible).elim
      · change 2 * (∑ j ∈ Finset.range (extreme witness + 1), fairMass m j) ≤ alpha at valid
        simpa only [eq] using valid
    have below : last ≤ m := by
      have within := Finset.mem_range.mp (Finset.mem_filter.mp win).1
      have repr : extreme witness = last := eq
      rw [← repr]
      exact (min_le_left _ _).trans (by omega)
    let left : ℕ → ℝ := fun k => if k ≤ last then fairMass m k else 0
    let right : ℕ → ℝ := fun k => if m-k ≤ last then fairMass m k else 0
    have envelope :
        (∑ k ∈ indices, if twoSided m k ≤ alpha then fairMass m k else 0) ≤
          ∑ k ∈ indices, (left k + right k) := by
      apply Finset.sum_le_sum
      intro k ki
      by_cases good : twoSided m k ≤ alpha
      · have mem : k ∈ rejected := Finset.mem_filter.mpr ⟨ki, good⟩
        have bound : extreme k ≤ last := Finset.le_max' _ _ (Finset.mem_image_of_mem _ mem)
        rcases min_le_iff.mp bound with l | r
        · have u : 0 ≤ right k := by dsimp [right]; split <;> simp [nonneg]
          simp only [good, if_pos, left, l, le_add_iff_nonneg_right]
          exact u
        · have u : 0 ≤ left k := by dsimp [left]; split <;> simp [nonneg]
          simp only [good, if_pos, right, r, le_add_iff_nonneg_left]
          exact u
      · have l : 0 ≤ left k := by dsimp [left]; split <;> simp [nonneg]
        have r : 0 ≤ right k := by dsimp [right]; split <;> simp [nonneg]
        simpa only [if_neg good] using add_nonneg l r
    have leftRange : (∑ k ∈ indices, left k) = ∑ j ∈ Finset.range (last+1), fairMass m j := by
      unfold left
      rw [← Finset.sum_filter]
      congr 1
      ext k
      simp only [indices, Finset.mem_filter, Finset.mem_range]
      omega
    have reflected : (∑ k ∈ indices, right k) = ∑ k ∈ indices, left k := by
      refine Finset.sum_bij (fun k _ => m-k) ?_ ?_ ?_ ?_
      · intro k _
        simp only [indices, Finset.mem_range]
        omega
      · intro i hi j hj eq'
        simp only [indices, Finset.mem_range] at hi hj
        omega
      · intro j hj
        simp only [indices, Finset.mem_range] at hj
        refine ⟨m-j, ?_, by omega⟩
        simp only [indices, Finset.mem_range]
        omega
      · intro k hk
        simp only [indices, Finset.mem_range] at hk
        have symm : fairMass m (m-k) = fairMass m k := by
          unfold fairMass
          rw [Nat.choose_symm (by omega : k ≤ m)]
        simp only [left, right, symm]
    change (∑ k ∈ indices, if twoSided m k ≤ alpha then fairMass m k else 0) ≤ alpha
    apply envelope.trans
    rw [Finset.sum_add_distrib, reflected, leftRange, ← two_mul]
    exact cap
  · have all : ∀ k ∈ indices, ¬ twoSided m k ≤ alpha := by
      intro k ki hk
      exact empty ⟨k, Finset.mem_filter.mpr ⟨ki,hk⟩⟩
    change (∑ k ∈ indices, if twoSided m k ≤ alpha then fairMass m k else 0) ≤ alpha
    have total : (∑ k ∈ indices, if twoSided m k ≤ alpha then fairMass m k else 0) = 0 := by
      exact Finset.sum_eq_zero (fun k hk => if_neg (all k hk))
    rw [total]
    exact ha.1.le
private theorem multinomial_typeMass (n : Counts) (w : Law) :
    typeMass n w = (Nat.multinomial Finset.univ n : ℝ) * likelihood n w := by
  unfold typeMass
  congr 1
  have coeff : (∏ i, ((n i).factorial : ℝ)) * (Nat.multinomial Finset.univ n : ℝ) =
      ((∑ i, n i).factorial : ℝ) := by
    exact_mod_cast Nat.multinomial_spec Finset.univ n
  rw [← coeff, mul_comm]
  exact mul_div_cancel_right₀ _ (by positivity)

private theorem total_typeMass (N : ℕ) (w : Law) :
    (∑ v ∈ typeGrid N, typeMass (fun i => (v i).val) w) = (∑ i, w i)^N := by
  rw [Finset.sum_pow_eq_sum_piAntidiag]
  refine Finset.sum_bij (fun v _ i => (v i).val) ?_ ?_ ?_ ?_
  · intro v mem
    exact Finset.mem_piAntidiag.mpr ⟨(Finset.mem_filter.mp mem).2, by simp⟩
  · intro v _ z _ same
    funext i
    exact Fin.ext (congrFun same i)
  · intro n hn
    have hsum := (Finset.mem_piAntidiag.mp hn).1
    have fit (i : Cell) : n i ≤ N := hsum ▸
      (Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    let v (i : Cell) : Fin (N+1) := ⟨n i, by have := fit i; omega⟩
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsum⟩, rfl⟩
  · intro v _
    exact multinomial_typeMass _ _

private def stat (n : Counts) (score : Cell → ℝ) : ℝ := ∑ i, (n i : ℝ) * score i

private theorem typeMass_exp_tilt (n : Counts) (p : Law) (score : Cell → ℝ) :
    typeMass n p * Real.exp (stat n score) =
      typeMass n (fun i => p i * Real.exp (score i)) := by
  rw [multinomial_typeMass, multinomial_typeMass, mul_assoc, stat, Real.exp_sum]
  congr 1
  unfold likelihood
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [mul_pow, Real.exp_natCast_mul]

private theorem countEvent_exp_bound (N : ℕ) (p : Law) (hp : law p) (score : Cell → ℝ)
    (event : Counts → Prop) [DecidablePred event]
    (nonnegative : ∀ n, (∑ i, n i) = N → event n → 0 ≤ stat n score) :
    countEvent N p event ≤ (∑ i, p i * Real.exp (score i))^N := by
  rw [← total_typeMass N (fun i => p i * Real.exp (score i))]
  unfold countEvent
  apply Finset.sum_le_sum
  intro v hv
  let n : Counts := fun i => (v i).val
  have multinom_nonnegative : 0 ≤ typeMass n p := by
    rw [multinomial_typeMass]
    exact mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg (fun i _ => pow_nonneg (hp.1 i) _))
  change (if event n then typeMass n p else 0) ≤ typeMass n (fun i => p i * Real.exp (score i))
  rw [← typeMass_exp_tilt]
  by_cases he : event n
  · have exponent : 0 ≤ stat n score := nonnegative n (Finset.mem_filter.mp hv).2 he
    rw [ite_eq_left he]
    have factor : 1 ≤ Real.exp (stat n score) := by
      simpa only [Real.exp_zero] using Real.exp_le_exp.mpr exponent
    simpa only [mul_one] using mul_le_mul_of_nonneg_left factor multinom_nonnegative
  · rw [ite_eq_right he]
    exact mul_nonneg multinom_nonnegative (Real.exp_pos _).le

private theorem score_with_negative_mean_decays (p : Law) (hp : law p) (score : Cell → ℝ)
    (h : (∑ i, p i * score i) < 0) :
    ∃ t > 0, (∑ i, p i * Real.exp (t * score i)) < 1 := by
  let mgf (t : ℝ) := ∑ i, p i * Real.exp (t * score i)
  have start : mgf 0 = 1 := by simpa [mgf] using hp.2
  have derivative : HasDerivAt mgf (∑ i, p i * score i) 0 := by
    unfold mgf
    apply HasDerivAt.fun_sum
    intro i _
    simpa using ((((hasDerivAt_id (0:ℝ)).mul_const (score i)).exp).const_mul (p i))
  have negSlope : ∀ᶠ t in 𝓝[≠] (0:ℝ), slope mgf 0 t < 0 :=
    (hasDerivAt_iff_tendsto_slope.mp derivative).eventually (eventually_lt_nhds h)
  have pos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have subset : Set.Ioi (0:ℝ) ⊆ {0}ᶜ := by
    intro y hy
    simpa using ne_of_gt hy
  have near := (negSlope.filter_mono (nhdsWithin_mono _ subset)).and pos
  obtain ⟨t, slope_neg, t_pos⟩ := near.exists
  refine ⟨t, t_pos, ?_⟩
  change mgf t < 1
  rw [slope_def_field, sub_zero, start] at slope_neg
  have lt := (div_lt_iff₀ t_pos).mp slope_neg
  exact sub_neg.mp (by simpa only [zero_mul] using lt)

private def splitValue (sign : ℝ) (i : Cell) : ℝ := if i = 2 then sign else if i = 3 then -sign else 0

private theorem split_mean (weights : Cell → ℝ) (sgn : ℝ) :
    (∑ i, weights i * splitValue sgn i) = sgn * (weights 2 - weights 3) := by
  simp [Fin.sum_univ_succ, splitValue]
  ring

private theorem true_tail_bound (p : Law) (hp : law p) (sgn : ℝ)
    (d : 0 < sgn * (p 2 - p 3)) :
    ∃ b : ℝ, 0 ≤ b ∧ b < 1 ∧ ∀ N : ℕ,
      countEvent N p (fun n => sgn * ((n 2 : ℝ) - n 3) ≤ (sgn * (p 2 - p 3) / 2) * N) ≤ b^N := by
  let δ := sgn * (p 2 - p 3) / 2
  let centered i := δ - splitValue sgn i
  have mean : (∑ i, p i * centered i) < 0 := by
    simp_rw [centered, mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hp.2, one_mul, split_mean]
    dsimp [δ]
    linarith
  obtain ⟨t, t_pos, lt⟩ := score_with_negative_mean_decays p hp centered mean
  let b := ∑ i, p i * Real.exp (t * centered i)
  refine ⟨b, Finset.sum_nonneg (fun i _ => mul_nonneg (hp.1 i) (Real.exp_pos _).le), lt, ?_⟩
  intro N
  apply countEvent_exp_bound N p hp (fun i => t * centered i)
  intro n hsum accept
  have castSum : (∑ i, (n i : ℝ)) = N := by exact_mod_cast hsum
  have eval : stat n (fun i => t * centered i) = t * (δ * N - sgn * ((n 2 : ℝ) - n 3)) := by
    calc
      _ = t * ∑ i, (n i : ℝ) * centered i := by
        unfold stat
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        simp_rw [centered, mul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, castSum, split_mean]
        ring
  rw [eval]
  exact mul_nonneg t_pos.le (sub_nonneg.mpr accept)


/-- An exponential tilt of the centered fair score has a negative derivative at
the origin when its drift is decreased by a positive amount. -/
private theorem fairTilt_small (delta : ℝ) (positive : 0 < delta) :
    ∃ t : ℝ, 0 < t ∧
      Real.exp (t * (-1 - delta)) / 2 + Real.exp (t * (1 - delta)) / 2 < 1 := by
  let G (t : ℝ) := Real.exp (t * (-1 - delta)) / 2 + Real.exp (t * (1 - delta)) / 2
  have zero : G 0 = 1 := by norm_num [G]
  have first := (((hasDerivAt_id (0 : ℝ)).mul_const (-1 - delta)).exp).div_const (2 : ℝ)
  have second := (((hasDerivAt_id (0 : ℝ)).mul_const (1 - delta)).exp).div_const (2 : ℝ)
  have slope : HasDerivAt G (-delta) 0 := by
    convert first.add second using 1
    · rfl
    · simp [id]
      ring
  have negative : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), t⁻¹ * (G t - 1) < 0 := by
    have derivative := slope.tendsto_slope_zero_right
    have eventually := derivative.eventually (eventually_lt_nhds (neg_neg_of_pos positive))
    simpa [zero, smul_eq_mul] using eventually
  have right : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, tPos, drop⟩ := (right.and negative).exists
  refine ⟨t, tPos, ?_⟩
  by_contra! noDrop
  exact (not_lt_of_ge (mul_nonneg (inv_nonneg.mpr tPos.le) (sub_nonneg.mpr noDrop))) drop

private theorem fair_low_tail_gap (m k : ℕ) (km : k ≤ m) :
    |(2 : ℝ) * k - m| = (m : ℝ) - 2 * (min k (m-k) : ℕ) := by
  have castSub : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := Nat.cast_sub km
  by_cases lower : k ≤ m-k
  · have lr : (k : ℝ) ≤ ((m-k : ℕ) : ℝ) := by exact_mod_cast lower
    rw [castSub] at lr
    rw [min_eq_left lower, abs_of_nonpos (by linarith)]
    ring
  · have high : m-k ≤ k := le_of_not_ge lower
    have hr : (((m-k : ℕ) : ℝ)) ≤ (k : ℝ) := by exact_mod_cast high
    rw [castSub] at hr
    rw [min_eq_right high, castSub, abs_of_nonneg (by linarith)]
    ring

private theorem fairTilt_summand (m j : ℕ) (jm : j ≤ m) (t delta : ℝ) :
    (Real.exp (t * (-1 - delta)) / 2) ^ j *
      (Real.exp (t * (1 - delta)) / 2) ^ (m - j) * (m.choose j : ℝ) =
        fairMass m j * Real.exp (t * ((1 - delta) * (m : ℝ) - 2 * (j : ℝ))) := by
  have partition : (2 : ℝ)^j * 2^(m-j) = 2^m := by
    rw [← pow_add, Nat.add_sub_of_le jm]
  have exponent :
      (t * (-1 - delta)) * (j : ℝ) + (t * (1 - delta)) * ((m-j : ℕ) : ℝ)
        = t * ((1 - delta) * (m : ℝ) - 2 * (j : ℝ)) := by
    rw [Nat.cast_sub jm]
    ring
  calc
    _ = fairMass m j * (Real.exp (t * (-1 - delta)) ^ j *
      Real.exp (t * (1 - delta)) ^ (m-j)) := by
        rw [div_pow, div_pow, div_mul_div_comm, partition, fairMass]
        ring
    _ = _ := by rw [← Real.exp_mul_natCast, ← Real.exp_mul_natCast, ← Real.exp_add, exponent]

/-- A fair two-sided binomial tail with a prescribed linear excess decays
geometrically with the number of trials. -/
private theorem fair_twoSided_exponential (delta : ℝ) (positive : 0 < delta) :
    ∃ b : ℝ, 0 ≤ b ∧ b < 1 ∧ ∀ m k : ℕ, k ≤ m →
      delta * (m : ℝ) ≤ |(2 : ℝ) * k - m| → twoSided m k ≤ 2 * b ^ m := by
  obtain ⟨t, tPos, small⟩ := fairTilt_small delta positive
  let A := Real.exp (t * (-1 - delta)) / 2
  let B := Real.exp (t * (1 - delta)) / 2
  have nonnegA : 0 ≤ A := by dsimp [A]; positivity
  have nonnegB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨A + B, add_nonneg nonnegA nonnegB, small, ?_⟩
  intro m k km excess
  let r := min k (m-k)
  have rm : r ≤ m := (min_le_left k (m-k)).trans km
  have separation : delta * (m : ℝ) ≤ (m : ℝ) - 2 * (r : ℝ) :=
    (fair_low_tail_gap m k km) ▸ excess
  have domination : ∀ j ∈ Finset.range (r+1), fairMass m j ≤
      A^j * B^(m-j) * (m.choose j : ℝ) := by
    intro j hj
    have jr : j ≤ r := by simpa using Finset.mem_range.mp hj
    have jReal : (j : ℝ) ≤ r := by exact_mod_cast jr
    have score : 0 ≤ (1 - delta) * (m : ℝ) - 2 * (j : ℝ) := by linarith
    have expGe : 1 ≤ Real.exp (t * ((1 - delta) * (m : ℝ) - 2 * (j : ℝ))) := by
      simpa using Real.exp_le_exp.mpr (mul_nonneg tPos.le score)
    rw [fairTilt_summand m j (jr.trans rm) t delta]
    exact le_mul_of_one_le_right (by unfold fairMass; positivity) expGe
  have total : (∑ j ∈ Finset.range (r+1), fairMass m j) ≤ (A + B)^m := by
    rw [add_pow]
    apply (Finset.sum_le_sum domination).trans
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ rm))
    intro j _ _
    positivity
  exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left total (by norm_num))

theorem wrong_split_consistency (p : Law) (hp : law p) (gap : p 2≠p 3)
    (alpha : ℝ) (ha : 0<alpha ∧ alpha<1) :
    Tendsto (fun N => countEvent N p (fun n => alpha<twoSided (n 2+n 3) (n 2)))
      atTop (nhds 0) := by
  let sgn : ℝ := if p 3 < p 2 then 1 else -1
  have direction : sgn = 1 ∨ sgn = -1 := by unfold sgn; split <;> simp
  have drift : 0 < sgn * (p 2 - p 3) := by
    rcases lt_or_gt_of_ne gap with small | large
    · simp [sgn, not_lt_of_ge small.le, sub_pos.mpr small]
    · simp [sgn, large, sub_pos.mpr large]
  let δ := sgn * (p 2 - p 3) / 2
  have positive : 0 < δ := half_pos drift
  obtain ⟨b, bNonneg, bBelow, trueBound⟩ := true_tail_bound p hp sgn drift
  obtain ⟨c, cNonneg, cBelow, fairBound⟩ := fair_twoSided_exponential δ positive
  have trueLimit : Tendsto (fun N : ℕ => b^N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one bNonneg bBelow
  have fairLimit : Tendsto (fun m : ℕ => 2*c^m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one cNonneg cBelow).const_mul (2:ℝ)
  obtain ⟨M, small⟩ := eventually_atTop.mp (fairLimit.eventually (eventually_lt_nhds ha.1))
  obtain ⟨N₀, past⟩ := exists_nat_ge ((M:ℝ)/δ)
  have enough (N : ℕ) (hN : N₀ ≤ N) : (M:ℝ) ≤ δ * N := by
    have cast : (N₀:ℝ) ≤ N := by exact_mod_cast hN
    have bound := (div_le_iff₀ positive).mp (past.trans cast)
    simpa [mul_comm] using bound
  have in_failure (N : ℕ) (hN : N₀ ≤ N) (n : Counts) (nsum : ∑ i, n i = N)
      (accept : alpha < twoSided (n 2+n 3) (n 2)) :
      sgn * ((n 2:ℝ) - n 3) ≤ δ*N := by
    by_contra! high
    let m := n 2 + n 3
    have countBound : m ≤ N := by
      have total := nsum
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at total
      change n 0 + (n 1 + (n 2 + (n 3 + n 4))) = N at total
      dsimp [m]
      omega
    have n₂ : 0 ≤ (n 2:ℝ) := Nat.cast_nonneg _
    have n₃ : 0 ≤ (n 3:ℝ) := Nat.cast_nonneg _
    have mReal : (m:ℝ) = (n 2:ℝ) + (n 3:ℝ) := Nat.cast_add _ _
    have rewrite : (2:ℝ)*(n 2) - m = (n 2:ℝ) - n 3 := by rw [mReal]; ring
    have absBound : sgn * ((n 2:ℝ) - n 3) ≤ |(2:ℝ)*(n 2) - m| := by
      rw [rewrite]
      rcases direction with h | h
      · simpa [h] using le_abs_self ((n 2:ℝ) - n 3)
      · rw [h, neg_one_mul]
        exact neg_le_abs _
    have mEnough : M ≤ m := by
      have upper : |(2:ℝ)*(n 2) - m| ≤ (m:ℝ) := by
        rw [rewrite, mReal, abs_le]
        constructor <;> linarith
      have h := (enough N hN).trans (high.le.trans (absBound.trans upper))
      exact_mod_cast h
    have separation : δ * (m:ℝ) ≤ |(2:ℝ)*(n 2) - m| := by
      have cast : (m:ℝ) ≤ N := by exact_mod_cast countBound
      exact (mul_le_mul_of_nonneg_left cast positive.le).trans (high.le.trans absBound)
    have fair := fairBound m (n 2) (Nat.le_add_right _ _) separation
    exact (not_lt_of_ge (fair.trans (small m mEnough).le)) accept
  have nonneg (N : ℕ) : 0 ≤ countEvent N p (fun n => alpha < twoSided (n 2+n 3) (n 2)) := by
    apply Finset.sum_nonneg
    intro v _
    split
    · rw [multinomial_typeMass]
      exact mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg (fun i _ => pow_nonneg (hp.1 i) _))
    · exact le_rfl
  apply squeeze_zero' (Eventually.of_forall nonneg) _ trueLimit
  refine eventually_atTop.mpr ⟨N₀, fun N hN => ?_⟩
  apply le_trans _ (trueBound N)
  unfold countEvent
  apply Finset.sum_le_sum
  intro v hv
  let n : Counts := fun i => (v i).val
  have nsum : ∑ i, n i = N := (Finset.mem_filter.mp hv).2
  by_cases accepted : alpha < twoSided (n 2+n 3) (n 2)
  · have failure := in_failure N hN n nsum accepted
    change (if alpha < twoSided (n 2+n 3) (n 2) then typeMass n p else 0) ≤
      (if sgn * ((n 2:ℝ) - n 3) ≤ δ*(N:ℝ) then typeMass n p else 0)
    simp [accepted, failure]
  · change (if alpha < twoSided (n 2+n 3) (n 2) then typeMass n p else 0) ≤
      (if sgn * ((n 2:ℝ) - n 3) ≤ δ*(N:ℝ) then typeMass n p else 0)
    rw [ite_eq_right accepted]
    split
    · rw [multinomial_typeMass]
      exact mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg (fun i _ => pow_nonneg (hp.1 i) _))
    · exact le_rfl

end TripletRegion
