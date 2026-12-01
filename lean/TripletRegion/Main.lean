module
public import TripletRegion.Defs
public noncomputable section
namespace TripletRegion
open MeasureTheory Set Filter
open scoped BigOperators Topology Classical

theorem match_cells (o i : Taxon) (u a b : ℝ) :
    matches (probs o u a b) i=if i=o then pairMatch u b else pairMatch u a := by
  fin_cases o <;> fin_cases i <;> simp [probs,matches,oddCell]

theorem normalization (o : Taxon) (u a b : ℝ) : ∑ i,probs o u a b i=1 := by
  fin_cases o <;> simp [probs,Fin.sum_univ_succ] <;> ring

theorem recover_fidelity (u c : ℝ) (hu : u<1) (hc : 0≤c) :
    Real.sqrt ((pairMatch u c-u)/(1-u))=c := by
  have h : (pairMatch u c-u)/(1-u)=c^2 := by
    unfold pairMatch; field_simp [sub_ne_zero.mpr hu.ne']; ring
  rw [h,Real.sqrt_sq hc]

theorem response_actual (u a b : ℝ) (hu : u<1) (hb : 0≤b) :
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

theorem response_decreases (H D : ℝ) (hD : 0<D) (hDH : D≤H) (hH : H<1) :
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
      have bprime := ((num.div den dpos.ne').sqrt rad.ne')
      have left := id'.mul (hasDerivAt_const u H)
      have factor := (hasDerivAt_const u D).sub id'
      have twice := (hasDerivAt_const u (2:ℝ)).mul id'
      have affine := twice.add (((hasDerivAt_const u (1:ℝ)).sub twice).mul bprime)
      have final := (left.add (factor.mul affine)).deriv
      change deriv (fun v => v*H+(D-v)*(2*v+(1-2*v)*Real.sqrt ((H-v)/(1-v)))) u=_
      rw [final]
      change _=H-(2*u+(1-2*u)*b)+(D-u)*(2*(1-b)-(1-2*u)*(1-b^2)/(2*b*(1-u)))
      fold b
      field_simp [bp.ne',dpos.ne']
      have rel := (eq_div_iff dpos.ne').mp bs
      nlinarith [rel,congrArg (fun r : ℝ => (D-u)*(1-2*u)*r) rel]
    have e := slope_endpoints u b (by linarith) bp
    change pairMatch u b-A=_ ∧ pairMatch u b-A+(pairMatch u b-u)*dA=_ at e
    rw [←Hrep] at e
    have low : H-A<0 := by rw [e.1]; nlinarith [mul_pos (sub_pos.mpr b1)
      (add_pos (mul_pos dpos bp) hu)]
    have high : H-A+(H-u)*dA<0 := by
      rw [e.2]
      have j : 0<(3-2*u)*b+2*u := add_pos (mul_pos (by linarith) bp) (by linarith)
      nlinarith [mul_pos (sq_pos_of_pos (sub_pos.mpr b1)) j]
    rw [slope]
    by_cases h : 0≤dA
    · nlinarith [mul_nonneg (sub_nonneg.mpr hDH) h]
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ud.le) (le_of_not_ge h)]

theorem image_iff (p : Law) (hp : law p) : (∃ x : Param, x.good ∧ x.p=p) ↔ imageTest p := by
  -- Necessity follows from match_cells, response_actual, strict clock order.
  -- For sufficiency take the two square roots in recover_fidelity. Recover
  -- the odd cells from matches and p 4, and the remaining cell from sum=1.
  sorry

private theorem pop_bounds (x : Param) (hx : x.good) :
    let u := (x.s:ℝ)⁻¹
    0<u ∧ u≤1/2 ∧ u<pairMatch u x.a ∧ pairMatch u x.a<pairMatch u x.b ∧
      pairMatch u x.b<1 := by
  obtain ⟨hs,ha,hab,hb⟩ := hx
  have hs' : (2:ℝ)≤x.s := by exact_mod_cast hs
  have spos : 0<(x.s:ℝ) := by linarith
  have half : (x.s:ℝ)⁻¹≤1/2 := by rw [inv_eq_one_div]; apply one_div_le_one_div_of_le <;> linarith
  dsimp; refine ⟨inv_pos.mpr spos,half,?_,?_,?_⟩ <;> unfold pairMatch
  · nlinarith [mul_pos (show 0<1-(x.s:ℝ)⁻¹ by linarith) (sq_pos_of_pos ha)]
  · have h := mul_pos (show 0<1-(x.s:ℝ)⁻¹ by linarith)
        (mul_pos (sub_pos.mpr hab) (add_pos (lt_trans ha hab) ha))
    nlinarith
  · have h := mul_pos (show 0<1-(x.s:ℝ)⁻¹ by linarith)
        (mul_pos (sub_pos.mpr hb) (show 0<1+x.b by linarith))
    nlinarith

theorem model_law (x : Param) (hx : x.good) : law x.p := by
  obtain ⟨hu,hu2,hD,hDH,hH⟩ := pop_bounds x hx
  let u := (x.s:ℝ)⁻¹
  let H := pairMatch u x.b
  let D := pairMatch u x.a
  let J := triple u H D x.b
  have hb := hx.2.2.2
  have ha := hx.2.1
  have hab := hx.2.2.1
  have hA : 0≤2*u+(1-2*u)*x.b := by
    have : 0≤1-2*u := by dsimp [u]; linarith
    positivity
  have jpos : 0≤J := add_nonneg (mul_nonneg hu.le (le_trans hu.le (le_trans hD.le hDH.le)))
    (mul_nonneg (sub_nonneg.mpr hD.le) hA)
  have cross : 0≤D-J := by
    have rhs : D-J=u*(1-H)+(D-u)*(1-2*u)*(1-x.b) := by dsimp [J,triple]; ring
    rw [rhs]
    have t : 0≤1-2*u := by dsimp [u]; linarith
    exact add_nonneg (mul_nonneg hu.le (sub_nonneg.mpr hH.le))
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr hD.le) t) (sub_nonneg.mpr hb.le))
  have sister : 0≤H-J := by change 0≤H-J; linarith
  have allDiff : 0≤1-H-2*D+2*J := by
    have ident : 1-H-2*D+2*J=(1-u)*(1-2*u)*(1-x.b)*(1+x.b-2*x.a^2) := by
      dsimp [J,H,D,triple,pairMatch]; ring
    have a2 : x.a^2≤x.a := by nlinarith [mul_nonneg ha.le (show 0≤1-x.a by linarith)]
    have t : 0≤1-2*u := by dsimp [u]; linarith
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
    simpa [Param.p,match_cells] using congrArg (fun p => matches p i) same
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
  have eqf (c d : ℝ) (hc : 0≤c) (hd : 0≤d)
      (e : pairMatch (x.s:ℝ)⁻¹ c=pairMatch (y.s:ℝ)⁻¹ d) : c=d := by
    rw [←recover_fidelity _ _ ux1 hc, e,hu,recover_fidelity _ _ uy1 hd]
  exact Param.ext ho hs (eqf _ _ hx.2.1.le hy.2.1.le D)
    (eqf _ _ (lt_trans hx.2.1 hx.2.2.1).le (lt_trans hy.2.1 hy.2.2.1).le H)

theorem infinite_limit (H D : ℝ) : response H D 0=D*Real.sqrt H := by
  simp [response,triple]

theorem star_symmetry (o t : Taxon) (u a : ℝ) : probs o u a a=probs t u a a := by
  simp [probs]

theorem zero_time_law (o : Taxon) (u a : ℝ) : ∀ i, matches (probs o u a 1) i=
    (if i=o then 1 else pairMatch u a) ∧ probs o u a 1 4=pairMatch u a := by
  intro i; rw [match_cells]; simp [probs,pairMatch,triple]; ring

theorem zero_rate_law (o : Taxon) (u : ℝ) : probs o u 1 1=![0,0,0,0,1] := by
  fin_cases o <;> ext i <;> fin_cases i <;> simp [probs,pairMatch,triple] <;> ring

theorem coverage {N : ℕ} (p : Law) (hp : law p) (alpha : ℝ) (ha : 0<alpha ∧ alpha<1) :
    (∑ z : Fin N → Cell, if bad z p alpha then ∏ i,p (z i) else 0)≤alpha := by
  classical
  -- Partition rejected strings by the shortest rejected prefix. Its true
  -- string probability is at most alpha times its predictive probability.
  -- Summing cylinder masses is valid even when p has a null cell, and the
  -- disjoint first-crossing cylinders have total predictive mass at most 1.
  sorry

theorem parameter_coverage {N : ℕ} (x : Param) (hx : x.good) (alpha : ℝ) (ha : 0<alpha ∧ alpha<1) :
    (∑ z : Fin N → Cell, if bad z x.p alpha then ∏ i,x.p (z i) else 0)≤alpha := by
  exact coverage x.p (model_law x hx) alpha ha

theorem kl_contraction (n : Counts) (p : Law) (hp : law p) (alpha : ℝ)
    (ha : 0<alpha ∧ alpha<1) (pos : 0<∑ i,n i) (h : retain n alpha p) :
    KL (empirical n) p<Real.log ((((∑ i,n i)+4).choose 4:ℝ)/alpha)/(∑ i,n i) := by
  -- The maximum-likelihood probability of the observed count type is at
  -- most one. Its probability under the predictive law is 1/binom(N+4,4).
  -- Take logs and use positivity on every observed category.
  sorry

theorem stable_inverse (x : Param) (hx : x.good) (xs : ℕ → Param) (hs : ∀ n,(xs n).good)
    (h : Tendsto (fun n => lawDistance (xs n).p x.p) atTop (nhds 0)) :
    (∀ᶠ n in atTop,(xs n).o=x.o ∧ (xs n).s=x.s) ∧
    Tendsto (fun n => (xs n).rate) atTop (nhds x.rate) ∧
    Tendsto (fun n => (xs n).time) atTop (nhds x.time) := by
  -- Compactify the reciprocal alphabet by its sole accumulation point 0.
  -- Every subsequential limit lies in the closed clock triangle. The strict
  -- population inverse and infinite_limit exclude all spurious limits.
  sorry

theorem alphabet_projection (n : Counts) (alpha : ℚ) (ha : 0<alpha ∧ alpha<1) (o : Taxon) :
    ∃ I : List NatInterval, ∀ s, projected n alpha o s ↔ ∃ J∈I,J.mem s := by
  -- Real quantifier elimination in a,b describes finitely many intervals
  -- in u. Reciprocal monotonicity turns each interval into an integer
  -- interval, permitting one unbounded interval if u tends to zero.
  sorry

theorem pooled_upper (n : Counts) (Npos : 0<∑ i,n i) (o : Taxon) (p : Law) (hp : law p)
    (symm : ∀ i j,i≠o → j≠o → p (oddCell i)=p (oddCell j)) :
    likelihood n p≤likelihood n (pooled n o) := by
  -- Factor the multinomial into four grouped categories and a fixed fair
  -- split. The grouped empirical frequencies maximize its likelihood.
  sorry

theorem pooled_excludes (n : Counts) (o : Taxon) (alpha : ℝ) (p : Law)
    (cap : likelihood n p≤likelihood n (pooled n o)) (exclude : ¬retain n alpha (pooled n o)) :
    ¬retain n alpha p := by
  unfold retain at *; exact fun h => exclude (lt_of_lt_of_le h cap)

theorem conditional_split (p : Law) (hp : law p) (symm : p 2=p 3) (N m k : ℕ) :
    countEvent N p (fun n => n 2+n 3=m ∧ n 2=k)=
    countEvent N p (fun n => n 2+n 3=m)*fairMass m k := by
  -- Multinomial grouping gives a binomial draw for the selected total;
  -- conditional on it exchangeability gives fairMass, also at total zero.
  sorry

theorem exact_tail_level (m : ℕ) (alpha : ℝ) (ha : 0<alpha ∧ alpha<1) :
    (∑ k∈Finset.range (m+1), if twoSided m k≤alpha then fairMass m k else 0)≤alpha := by
  -- The rejection set consists of two symmetric disjoint extreme tails.
  -- Each has mass at most alpha/2 by the definition of the last included k.
  sorry
theorem wrong_split_consistency (p : Law) (hp : law p) (gap : p 2≠p 3)
    (alpha : ℝ) (ha : 0<alpha ∧ alpha<1) :
    Tendsto (fun N => countEvent N p (fun n => alpha<twoSided (n 2+n 3) (n 2)))
      atTop (nhds 0) := by
  -- The pool has positive mass. Its conditional success parameter differs
  -- from one half. Binomial concentration for the pool and for its split
  -- sends the acceptance probability at this false identification to zero.
  sorry
end TripletRegion
