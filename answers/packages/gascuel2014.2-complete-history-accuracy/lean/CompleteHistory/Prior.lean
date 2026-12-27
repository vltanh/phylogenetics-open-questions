import CompleteHistory.Main

namespace CompleteHistory
open Filter
open scoped Topology
noncomputable section

/-- Positive and negative difference histograms match under leaf-complement. -/
theorem priorCombine_sym (t : ℝ) (L R : PriorHist)
    (hL : L.negTwo = L.posTwo ∧ L.negOne = L.posOne)
    (hR : R.negTwo = R.posTwo ∧ R.negOne = R.posOne) :
    (priorCombine t L R).negTwo = (priorCombine t L R).posTwo ∧
    (priorCombine t L R).negOne = (priorCombine t L R).posOne := by
  rcases hL with ⟨hL2, hL1⟩
  rcases hR with ⟨hR2, hR1⟩
  unfold priorCombine PriorHist.negative PriorHist.positive
  constructor <;> dsimp <;> rw [hL2, hL1, hR2, hR1] <;> ring

theorem priorHist_sym (t : ℝ) (T : Tree) :
    (priorHist t T).negTwo = (priorHist t T).posTwo ∧
    (priorHist t T).negOne = (priorHist t T).posOne := by
  induction T with
  | leaf => simp [priorHist]
  | fork l r hl hr =>
      exact priorCombine_sym t _ _ hl hr

/-- Componentwise nonnegativity, including the sign-sentinel leaf. -/
theorem priorHist_nonnegative (t : ℝ) (ht : 0 ≤ t) (T : Tree) :
    0 ≤ (priorHist t T).negTwo ∧
    0 ≤ (priorHist t T).negOne ∧
    0 ≤ (priorHist t T).zero ∧
    0 ≤ (priorHist t T).posOne ∧
    0 ≤ (priorHist t T).posTwo := by
  induction T with
  | leaf => simp [priorHist]
  | fork l r hl hr =>
      rcases hl with ⟨hln2, hln1, hl0, hlp1, hlp2⟩
      rcases hr with ⟨hrn2, hrn1, hr0, hrp1, hrp2⟩
      have hln : 0 ≤ (priorHist t l).negative := add_nonneg hln2 hln1
      have hlp : 0 ≤ (priorHist t l).positive := add_nonneg hlp1 hlp2
      have hrn : 0 ≤ (priorHist t r).negative := add_nonneg hrn2 hrn1
      have hrp : 0 ≤ (priorHist t r).positive := add_nonneg hrp1 hrp2
      simp only [priorHist, priorCombine]
      exact ⟨mul_nonneg hln hrn,
        add_nonneg (mul_nonneg hln hr0) (mul_nonneg hl0 hrn),
        add_nonneg (mul_nonneg hl0 hr0)
          (mul_nonneg ht (add_nonneg (mul_nonneg hlp hrn) (mul_nonneg hln hrp))),
        add_nonneg (mul_nonneg hlp hr0) (mul_nonneg hl0 hrp),
        mul_nonneg hlp hrp⟩

/-- The tie histogram is bounded by twice t times the positive-gap histogram.
This is an inductive algebraic invariant of the five-state merge. -/
theorem priorHist_tie_bound (t : ℝ) (ht : 0 ≤ t) (T : Tree) :
    (priorHist t T).zero ≤ 2 * t * (priorHist t T).positive := by
  induction T with
  | leaf => simp [priorHist, PriorHist.positive, ht]
  | fork l r hl hr =>
      have hL := priorHist_nonnegative t ht l
      have hR := priorHist_nonnegative t ht r
      have hL0 := hL.2.2.1
      have hR0 := hR.2.2.1
      have hLp : 0 ≤ (priorHist t l).positive := add_nonneg hL.2.2.2.1 hL.2.2.2.2
      have hRp : 0 ≤ (priorHist t r).positive := add_nonneg hR.2.2.2.1 hR.2.2.2.2
      have hsymL := priorHist_sym t l
      have hsymR := priorHist_sym t r
      have hnL : (priorHist t l).negative = (priorHist t l).positive := by
        simp [PriorHist.negative, PriorHist.positive, hsymL.1, hsymL.2, add_comm]
      have hnR : (priorHist t r).negative = (priorHist t r).positive := by
        simp [PriorHist.negative, PriorHist.positive, hsymR.1, hsymR.2, add_comm]
      have hmul : (priorHist t l).zero * (priorHist t r).zero ≤
          (priorHist t l).zero * (2 * t * (priorHist t r).positive) :=
        mul_le_mul_of_nonneg_left hr hL0
      change (priorCombine t (priorHist t l) (priorHist t r)).zero ≤
        2 * t * (priorCombine t (priorHist t l) (priorHist t r)).positive
      simp only [priorCombine, PriorHist.positive, PriorHist.negative] at *
      nlinarith [mul_nonneg ht hLp, mul_nonneg ht hRp]

theorem parent_optimum (T : Tree) (o : Obs T) (b : Bool) :
    (∀ h : Ext T, withParent T o b ≤ changes T o h + different b (rootState T o h)) ∧
    ∃ h : Ext T, withParent T o b = changes T o h + different b (rootState T o h) := by
  unfold withParent
  constructor
  · intro h
    have hl := fitch_lower T o h
    have ht := outside_transport (fitchSet T o) b (rootState T o h)
    omega
  · obtain ⟨h,hr,hc⟩ := fitch_attains T o _ (choose_permits (fitchSet T o) b)
    exact ⟨h,by rw [hr,hc,choose_difference]⟩

theorem prior_pointwise (p a : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1/2)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (T : Tree) (o : Obs T) :
    (∀ h : Ext T, priorMass p a T o h ≤ priorBest p a T o) ∧
    ∃ h : Ext T, priorMass p a T o h = priorBest p a T o := by
  cases T with
  | leaf =>
    refine ⟨fun h => ?_,⟨PUnit.unit,?_⟩⟩ <;> simp [priorMass,rootState,rawMass,priorBest]
    exact le_rfl
  | fork l r =>
    let t := p/(1-p)
    have hq : 0 < 1 - p := by linarith
    have ht : 0 ≤ t := div_nonneg hp hq.le
    have ht' : t ≤ 1 := (div_le_one hq).2 (by linarith)
    let val := fun b : Bool =>
      t ^ (outside (fitchSet l o.1) b + outside (fitchSet r o.2) b) * (if b then 1-a else a)
    let scale := (1-p)^edgeCount (.fork l r) * (t^fitchScore l o.1 * t^fitchScore r o.2)
    have hs : 0 ≤ scale := by unfold scale; positivity
    have eq (b : Bool) : scale * val b = (1-p)^edgeCount (.fork l r) *
        t^(withParent l o.1 b + withParent r o.2 b) * (if b then 1-a else a) := by
      simp only [scale,val,withParent,pow_add]
      ring
    have he : priorBest p a (.fork l r) o = scale * max (val false) (val true) := by
      simp only [priorBest,priorTable,scale,val,t, Bool.false_eq_true, ↓reduceIte,mul_assoc]
    rw [he]
    constructor
    · intro h
      have hl := (parent_optimum l o.1 h.1).1 h.2.1
      have hr := (parent_optimum r o.2 h.1).1 h.2.2
      have hc : withParent l o.1 h.1 + withParent r o.2 h.1 ≤ changes (.fork l r) o h := by
        rw [changes]
        omega
      have hu : val h.1 ≤ max (val false) (val true) := by
        cases h.1
        · exact le_max_left _ _
        · exact le_max_right _ _
      apply le_trans _ (mul_le_mul_of_nonneg_left hu hs)
      rw [eq,priorMass,rawMass_factor p hq.ne',rootState]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one ht ht' hc) (by positivity)) (by split <;> linarith)
    · have hb : ∃ b, val b = max (val false) (val true) := by
        rcases le_total (val false) (val true) with hv|hv
        · exact ⟨true,(max_eq_right hv).symm⟩
        · exact ⟨false,(max_eq_left hv).symm⟩
      obtain ⟨b,hb⟩ := hb
      obtain ⟨i,hi⟩ := (parent_optimum l o.1 b).2
      obtain ⟨j,hj⟩ := (parent_optimum r o.2 b).2
      let h : Ext (.fork l r) := (b,i,j)
      refine ⟨h,?_⟩
      unfold priorMass
      rw [← hb,eq,rawMass_factor p hq.ne' (.fork l r) o h,rootState,hi,hj,changes]
      simp only [h,t,add_left_comm,add_comm]

theorem prior_pair (t : ℝ) (T : Tree) :
    (priorHist t T).positive = (pairPower t (leaves T)).1 ∧
    (priorHist t T).zero = (pairPower t (leaves T)).2 := by
  induction T with
  | leaf => simp [leaves,priorHist,PriorHist.positive,pairPower,combine]
  | fork l r hl hr =>
    have hn (u : Tree) (h :
        (priorHist t u).positive = (pairPower t (leaves u)).1) : (priorHist t u).negative = (pairPower t (leaves u)).1 := by
      rw [← h]
      simp only [PriorHist.negative,PriorHist.positive,(priorHist_sym t u).1,(priorHist_sym t u).2]
      ring
    simp only [leaves,← pairPower_add,priorHist,priorCombine,combine,hn l hl.1,hn r hr.1,hl.2,hr.2,PriorHist.positive]
    simp only [PriorHist.positive] at hl hr
    rw [← hl.1,← hr.1]
    constructor <;> ring

theorem prior_negative (t : ℝ) (T : Tree) :
    (priorHist t T).negative = (priorHist t T).positive := by
  simp only [PriorHist.negative,PriorHist.positive,(priorHist_sym t T).1,(priorHist_sym t T).2]
  ring

theorem prior_sum (p a : ℝ) (ht : 0 ≤ p/(1-p)) (T : Tree) :
    (∑ o, priorBest p a T o) = priorHistogramAccuracy p a T := by
  classical
  cases T with
  | leaf =>
    have h (f : Obs .leaf → ℝ) : (∑ o, f o) = f true + f false := Fintype.sum_bool f
    rw [h]
    simp [priorBest,priorHistogramAccuracy,rootState]
  | fork l r =>
    let t := p/(1-p)
    have eq (u : Tree) : histogram t u .zero = (priorHist t u).positive ∧
        histogram t u .one = (priorHist t u).positive ∧
        histogram t u .both = (priorHist t u).zero := by
      rw [(histogram_fold t u).1,(histogram_fold t u).2.1,(histogram_fold t u).2.2,
        fold_shape_independent,(prior_pair t u).1,(prior_pair t u).2]
      simp
    have he : (∑ x : Obs l, ∑ y : Obs r, t^fitchScore l x * t^fitchScore r y *
        priorTable t a (fitchSet l x) (fitchSet r y)) =
        ∑ s, ∑ u, histogram t l s * histogram t r u * priorTable t a s u :=
      regroup_kernel (fitchSet l) (fitchSet r) (fun x => t^fitchScore l x)
        (fun y => t^fitchScore r y) (priorTable t a)
    change (∑ o : Obs l × Obs r, (1-p)^edgeCount (.fork l r) *
      (t^fitchScore l o.1 * t^fitchScore r o.2 *
      priorTable t a (fitchSet l o.1) (fitchSet r o.2))) = _
    rw [← Finset.mul_sum,Fintype.sum_prod_type,he]
    simp only [sum_rootset,(eq l).1,(eq l).2.1,(eq l).2.2,(eq r).1,(eq r).2.1,(eq r).2.2]
    have hmax : max (t*a) (t*(1-a)) = t * max a (1-a) := by
      rcases le_total a (1-a) with h|h
      · rw [max_eq_right h,max_eq_right (mul_le_mul_of_nonneg_left h ht)]
      · rw [max_eq_left h,max_eq_left (mul_le_mul_of_nonneg_left h ht)]
    simp [priorTable,outside,permits,priorHistogramAccuracy,priorHist,priorCombine,
      prior_negative,show p/(1-p) = t from rfl,hmax]
    left
    ring

theorem prior_optimal (p a : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1/2)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (T : Tree) :
    (∀ d : Obs T → Ext T, (∑ o, priorMass p a T o (d o)) ≤ priorHistogramAccuracy p a T) ∧
    ∃ d : Obs T → Ext T, (∑ o, priorMass p a T o (d o)) = priorHistogramAccuracy p a T := by
  classical
  rw [← prior_sum p a (div_nonneg hp (by linarith))]
  have h := prior_pointwise p a hp hp' ha ha' T
  exact ⟨fun d => Finset.sum_le_sum fun o _ => (h o).1 (d o),
    ⟨fun o => Classical.choose (h o).2, Finset.sum_congr rfl fun o _ => Classical.choose_spec (h o).2⟩⟩


theorem gain_identity (a u : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (_hu : 0 ≤ u) (hu' : u ≤ 1) :
    max (a*u) (1-a) + max a ((1-a)*u) = pairGain a u := by
  have hs : (1-a)*u ≤ 1-a := mul_le_of_le_one_right (by linarith) hu'
  have ht : a*u ≤ a := mul_le_of_le_one_right ha hu'
  unfold pairGain
  rcases le_total a (1-a) with h|h
  · rw [max_eq_right (ht.trans h),max_eq_right h]
    rcases le_total a ((1-a)*u) with hv|hv
    · rw [max_eq_right hv,max_eq_right (by nlinarith : 1 ≤ (1-a)*(1+u))]
      ring
    · rw [max_eq_left hv,max_eq_left (by nlinarith : (1-a)*(1+u) ≤ 1)]
      ring
  · rw [max_eq_left (hs.trans h),max_eq_left h]
    rcases le_total (a*u) (1-a) with hv|hv
    · rw [max_eq_right hv,max_eq_left (by nlinarith : a*(1+u) ≤ 1)]
      ring
    · rw [max_eq_left hv,max_eq_right (by nlinarith : 1 ≤ a*(1+u))]
      ring

theorem prior_expansion (p a : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1/2)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (T : Tree) (hT : T ≠ .leaf) :
    let t := p/(1-p)
    let H := priorHist t T
    priorHistogramAccuracy p a T = (1-p)^edgeCount T *
      (H.posOne * pairGain a t + H.posTwo * pairGain a (t^2) + H.zero * max a (1-a)) := by
  have hq : 0 < 1-p := by linarith
  have ht : 0 ≤ p/(1-p) := div_nonneg hp hq.le
  have ht' : p/(1-p) ≤ 1 := (div_le_one hq).2 (by linarith)
  have ht2 := pow_le_one₀ ht ht' (n:=2)
  dsimp only
  rw [priorHistogramAccuracy,ite_eq_right hT]
  dsimp only
  rw [(priorHist_sym _ T).1,(priorHist_sym _ T).2,
    ← gain_identity a _ ha ha' ht ht', ← gain_identity a _ ha ha' (sq_nonneg _) ht2]
  ring

theorem split_formula (p a : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1/2)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (l r : Tree) :
    let t := p/(1-p)
    let v := pairPower t (leaves l + leaves r)
    let w := (pairPower t (leaves l)).1 * (pairPower t (leaves r)).1
    priorHistogramAccuracy p a (.fork l r) = (1-p)^(2*(leaves l+leaves r-1)) *
      (v.1 * pairGain a t + v.2 * max a (1-a) - w * (pairGain a t - pairGain a (t^2))) := by
  let t := p/(1-p)
  have hw : (priorHist t (.fork l r)).posTwo =
      (pairPower t (leaves l)).1 * (pairPower t (leaves r)).1 := by
    simp only [priorHist,priorCombine,(prior_pair t l).1,(prior_pair t r).1]
  have hv := (prior_pair t (.fork l r)).1
  unfold PriorHist.positive at hv
  simp only [leaves,hw] at hv
  dsimp only
  rw [prior_expansion p a hp hp' ha ha' _ (by simp)]
  rw [edgeCount_eq,(prior_pair t (.fork l r)).2,leaves,hw,eq_sub_of_add_eq hv]
  ring

theorem gain_strict (a t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    pairGain a (t^2) < pairGain a t ↔ 0 < t ∧ t < 1 ∧ 1 < max a (1-a) * (1+t) := by
  have h : 0 < max a (1-a) := by linarith [le_max_left a (1-a),le_max_right a (1-a)]
  unfold pairGain
  constructor
  · intro hv
    have hu := lt_of_le_of_lt (le_max_left _ _) hv
    have k : 1 < max a (1-a) * (1+t) := (lt_max_iff.mp hu).resolve_left (lt_irrefl _)
    rw [max_eq_right k.le] at hv
    have he := lt_of_le_of_lt (le_max_right _ _) hv
    have hm := lt_of_mul_lt_mul_left he h.le
    exact ⟨lt_of_le_of_ne ht (by rintro rfl; norm_num at hm),
      lt_of_le_of_ne ht' (by rintro rfl; norm_num at hm),k⟩
  · rintro ⟨h1,h2,h3⟩
    rw [max_eq_right h3.le]
    exact max_lt h3 (mul_lt_mul_of_pos_left (by nlinarith) h)


theorem size_bounds (t : ℝ) (ht : 0 ≤ t) (m n : ℕ) :
    (pairPower t (m+n+2)).1 ≤ (pairPower t (m+2)).1 * (pairPower t (n+2)).1 ∧
    (pairPower t (m+1)).1 * (pairPower t (n+1)).1 ≤ (pairPower t (m+n+1)).1 := by
  have nonneg (k : ℕ) : 0 ≤ (pairPower t k).1 ∧ 0 ≤ (pairPower t k).2 := by
    induction k with
    | zero => simp [pairPower]
    | succ k ih =>
      obtain ⟨h₁,h₂⟩ := ih
      simp only [pairPower,combine]
      constructor <;> positivity
  have h := (nonneg m).1
  have k := (nonneg n).1
  have c := (nonneg m).2
  have d := (nonneg n).2
  have hi := pairPower_add t m n
  simp only [pairPower,← hi,combine]
  constructor <;> nlinarith [show 0 ≤ 2*t*(pairPower t m).1*(pairPower t n).1 by positivity,
    show 0 ≤ 4*t^2*(pairPower t m).1*(pairPower t n).1 by positivity,
    show 0 ≤ 2*t*(pairPower t m).2*(pairPower t n).2 by positivity]

theorem size_separation (t : ℝ) (ht : 0 < t) (m : ℕ) :
    (pairPower t (m+2)).1 < (pairPower t (m+3)).1 := by
  have nonneg (k : ℕ) : 0 < (pairPower t (k+1)).1 ∧ 0 ≤ (pairPower t (k+1)).2 := by
    induction k with
    | zero => simp [pairPower,combine]
    | succ k ih =>
      obtain ⟨h₁,h₂⟩ := ih
      rw [pairPower]
      simp only [combine]
      constructor <;> positivity
  have hx := (nonneg m).1
  simp only [pairPower,combine] at hx ⊢
  nlinarith [mul_pos ht hx]

theorem prior_bounds (p a : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1/2)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (T : Tree) :
    accuracy p (leaves T - 1) ≤ priorHistogramAccuracy p a T ∧
    priorHistogramAccuracy p a T ≤ (1+2*(p/(1-p))) * accuracy p (leaves T - 1) := by
  have hq : 0 < 1-p := by linarith
  let t := p/(1-p)
  have ht : 0 ≤ t := div_nonneg hp hq.le
  have ht' : t ≤ 1 := (div_le_one hq).2 (by linarith)
  by_cases he : T = .leaf
  · subst T
    simp only [priorHistogramAccuracy,ite_true,leaves,Nat.sub_self,accuracy,mul_one]
    exact ⟨le_rfl,by change 1 ≤ 1+2*t; linarith⟩
  have hm : 1/2 ≤ max a (1-a) := by linarith [le_max_left a (1-a),le_max_right a (1-a)]
  have hM : max a (1-a) ≤ 1 := max_le ha' (by linarith)
  have hgain (u : ℝ) (hu : u ≤ t) : 1 ≤ pairGain a u ∧ pairGain a u ≤ 1+t := by
    refine ⟨le_max_left _ _,max_le (by linarith) ?_⟩
    exact (mul_le_mul_of_nonneg_left (show 1+u ≤ 1+t by linarith)
      (show 0 ≤ max a (1-a) by linarith)).trans (mul_le_of_le_one_left (by linarith) hM)
  let H := priorHist t T
  have hval : accuracy p (leaves T-1) = (1-p)^edgeCount T * (H.positive + H.zero/2) := by
    have hn := leaves_positive T
    rw [accuracy_score_formula p hq.ne',show leaves T-1+1=leaves T by omega,edgeCount_eq]
    unfold H scorePolynomial
    rw [(prior_pair t T).1,(prior_pair t T).2]
    unfold t
    ring
  obtain ⟨_,_,hz,h1,h2⟩ := priorHist_nonnegative t ht T
  have hd := priorHist_tie_bound t ht T
  have hleft := hgain t le_rfl
  have hright := hgain (t^2) (by nlinarith)
  rw [hval,prior_expansion p a hp hp' ha ha' T he]
  dsimp only [H,PriorHist.positive] at hd ⊢
  have hpow : 0 ≤ (1-p)^edgeCount T := by positivity
  unfold t at *
  constructor
  · apply mul_le_mul_of_nonneg_left _ hpow
    linarith [mul_le_mul_of_nonneg_left hleft.1 h1,mul_le_mul_of_nonneg_left hright.1 h2,
      mul_le_mul_of_nonneg_left hm hz]
  · rw [mul_left_comm (1+2*(p/(1-p)))]
    apply mul_le_mul_of_nonneg_left _ hpow
    linarith [mul_le_mul_of_nonneg_left hleft.2 h1,mul_le_mul_of_nonneg_left hright.2 h2,
      mul_le_mul_of_nonneg_left hM hz,mul_nonneg ht hz]

theorem prior_error (p a : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1/2)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (T : Tree) (k : ℕ) (hn : leaves T = k + 1) :
    0 ≤ priorHistogramAccuracy p a T - accuracy p k ∧
    priorHistogramAccuracy p a T - accuracy p k ≤ 4 * Real.sqrt (1 / ((k:ℝ)+1)) := by
  obtain ⟨hmin,hmax⟩ := prior_bounds p a hp hp' ha ha' T
  rw [hn,Nat.add_sub_cancel] at hmin hmax
  have hb : p/(1-p) ≤ 2*p := (div_le_iff₀ (by linarith : 0 < 1-p)).2 (by nlinarith)
  have hx := accuracy_positive p hp hp' k
  have hu := accuracy_global_upper p hp hp' k
  have hv := sq_le_sq₀ hx.le (Real.exp_pos _).le |>.mpr hu
  rw [sq,pow_two (Real.exp _),← Real.exp_add] at hv
  have hs : p * accuracy p k ≤ Real.sqrt (1/((k:ℝ)+1)) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,le_div_iff₀ (by positivity : 0 < (k:ℝ)+1)]
    let y := (5/2 : ℝ) * k * p^2
    have h0 : 0 ≤ (k:ℝ) * p^2 := by positivity
    have he : ((k:ℝ)+1)*p^2 ≤ Real.exp y := by
      apply le_trans _ (Real.add_one_le_exp y)
      unfold y
      nlinarith
    rw [show -(5 / 4) * (k : ℝ) * p ^ 2 + -(5 / 4) * (k : ℝ) * p ^ 2 = -y by
      unfold y; ring] at hv
    calc
      _ = ((k:ℝ)+1)*p^2 * (accuracy p k * accuracy p k) := by ring
      _ ≤ Real.exp y * Real.exp (-y) := mul_le_mul he hv (by positivity) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  exact ⟨sub_nonneg.mpr hmin,by linarith [mul_le_mul_of_nonneg_right hb hx.le]⟩

theorem prior_limits (p a : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1/2)
    (ha : ∀ i, 0 ≤ a i) (ha' : ∀ i, a i ≤ 1) (T : ℕ → Tree)
    (hn : ∀ i, leaves (T i) = i + 1) (c : ℝ) :
    Tendsto (fun i => priorHistogramAccuracy (p i) (a i) (T i)) atTop (𝓝 c) ↔
    Tendsto (fun i => accuracy (p i) i) atTop (𝓝 c) := by
  have hu := tendsto_one_div_add_atTop_nhds_zero_nat.sqrt.const_mul (4:ℝ)
  rw [Real.sqrt_zero,mul_zero] at hu
  have herr (i : ℕ) := prior_error (p i) (a i) (hp i) (hp' i) (ha i) (ha' i) (T i) i (hn i)
  have he : Tendsto (fun i => priorHistogramAccuracy (p i) (a i) (T i) - accuracy (p i) i)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun i => (herr i).1) (fun i => (herr i).2)
  constructor
  · intro h
    simpa using h.sub he
  · intro h
    simpa using he.add h

theorem rounding_bounds (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) (n : ℕ) (x y : ℝ)
    (h : Envelope r n x y) : 0 ≤ x ∧ r^n*x ≤ y ∧ y ≤ x := by
  induction h with
  | value hx => exact ⟨hx,by simp,le_rfl⟩
  | relax _ hn ih =>
    exact ⟨ih.1,(mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr hr' hn) ih.1).trans
      ih.2.1,ih.2.2⟩
  | add _ _ ih ig =>
    rw [mul_add]
    exact ⟨add_nonneg ih.1 ig.1,add_le_add ih.2.1 ig.2.1,add_le_add ih.2.2 ig.2.2⟩
  | @best n x y z w _ _ ih ig =>
    refine ⟨ih.1.trans (le_max_left _ _),?_,max_le_max ih.2.2 ig.2.2⟩
    rcases le_total x z with hu | hu
    · rw [max_eq_right hu]
      exact ig.2.1.trans (le_max_right _ _)
    · rw [max_eq_left hu]
      exact ih.2.1.trans (le_max_left _ _)
  | @times n m x y z w _ _ ih ig =>
    rw [pow_add,mul_mul_mul_comm]
    have hu := mul_nonneg (pow_nonneg hr _) ih.1 |>.trans ih.2.1
    have hv := mul_nonneg (pow_nonneg hr m) ig.1
    exact ⟨mul_nonneg ih.1 ig.1,mul_le_mul ih.2.1 ig.2.1 hv hu,
      mul_le_mul ih.2.2 ig.2.2 (hv.trans ig.2.1) ih.1⟩
  | roundDown _ lo hi ih =>
    rw [pow_succ',mul_assoc]
    exact ⟨ih.1,(mul_le_mul_of_nonneg_left ih.2.1 hr).trans lo,hi.trans ih.2.2⟩

theorem relative_error (e : ℝ) (he : 0 ≤ e) (he' : e ≤ 1) (n : ℕ)
    (hn : 0 < n) (x y : ℝ) (h : Envelope (1-e/n) n x y) :
    (1-e)*x ≤ y ∧ y ≤ x := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hr : 0 ≤ 1-e/n := sub_nonneg.mpr ((div_le_one hn0).mpr (he'.trans hn'))
  have hr' : 1-e/n ≤ 1 := sub_le_self _ (div_nonneg he hn0.le)
  obtain ⟨hx,lo,hi⟩ := rounding_bounds _ hr hr' n x y h
  have hpow (k : ℕ) : 1-(k:ℝ)*(e/n) ≤ (1-e/n)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,Nat.cast_succ]
      apply le_trans _ (mul_le_mul_of_nonneg_right ih hr)
      nlinarith [mul_nonneg (Nat.cast_nonneg k : 0 ≤ (k:ℝ)) (sq_nonneg (e/n))]
  have hh := hpow n
  rw [mul_div_cancel₀ _ hn0.ne'] at hh
  exact ⟨(mul_le_mul_of_nonneg_right hh hx).trans lo,hi⟩

end
end CompleteHistory
