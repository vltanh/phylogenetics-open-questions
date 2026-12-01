module
public import NeighbourWalk.Defs
public noncomputable section
namespace NeighbourWalk
open Set Filter
open scoped BigOperators Topology Classical

theorem cell_sum (H D J : ℝ) : ∑ i,fromMoments H D J i=1 := by
  simp [fromMoments,Fin.sum_univ_succ]; ring

theorem odd_gap (H D J : ℝ) : fromMoments H D J 1-fromMoments H D J 2=H-D ∧
    fromMoments H D J 2=fromMoments H D J 3 := by
  simp [fromMoments]; ring

theorem all_cells {s : ℕ} (pi : Root s) (U K : M s) (hp : rootLaw pi)
    (hu : stochastic U) (hk : stochastic K) :
    cells pi U K (U*K)=fromMoments (sister pi U K) (cross pi (U*K)) (joint pi U K (U*K)) := by
  -- Sum the jointLeaf weights over all labels with each required equality.
  -- One equal pair with the third distinct has mass its pair match minus J.
  -- Normalize all-different by complement of the other four categories.
  sorry

private theorem one_variance {s : ℕ} (U K : M s) (hu : stochastic U) (r i : Fin s) :
    ∑ h,U r h*(K h i-(U*K) r i)^2=
    (∑ h,U r h*(K h i)^2)-((U*K) r i)^2 := by
  let L := (U*K) r i
  calc
    _ = ∑ h,(U r h*(K h i)^2-2*L*(U r h*K h i)+L^2*U r h) := by
      apply Finset.sum_congr rfl; intro h _; dsimp [L]; ring
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,
        (hu r).2,←Matrix.mul_apply]
      dsimp [L]; ring

theorem variance_gap {s : ℕ} (pi : Root s) (U K : M s) (hu : stochastic U) :
    sister pi U K-cross pi (U*K)=energy pi U K (U*K) := by
  unfold sister cross energy
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r _
  rw [←mul_sub]; congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (f:=fun h i => U r h*(K h i)^2),
      Finset.sum_comm (f:=fun h i => U r h*(K h i-(U*K) r i)^2),←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro i _
  exact (one_variance U K hu r i).symm

theorem gap_vanishes_iff {s : ℕ} (pi : Root s) (U K : M s)
    (hp : rootLaw pi) (hu : stochastic U) :
    sister pi U K=cross pi (U*K) ↔
    ∀ r h i,0<pi r → 0<U r h → K h i=(U*K) r i := by
  rw [←sub_eq_zero,variance_gap pi U K hu]
  have inner (r h : Fin s) : 0≤∑ i,(K h i-(U*K) r i)^2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have middle (r : Fin s) : 0≤∑ h,U r h*∑ i,(K h i-(U*K) r i)^2 :=
    Finset.sum_nonneg (fun h _ => mul_nonneg ((hu r).1 h) (inner r h))
  constructor
  · intro he r h i hr hh
    obtain hrows := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => mul_nonneg (hp.1 r) (middle r))).mp he
    have row := (mul_eq_zero.mp (hrows r (Finset.mem_univ r))).resolve_left hr.ne'
    have hterms := (Finset.sum_eq_zero_iff_of_nonneg
      (fun h _ => mul_nonneg ((hu r).1 h) (inner r h))).mp row
    have term := (mul_eq_zero.mp (hterms h (Finset.mem_univ h))).resolve_left hh.ne'
    have hsing := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (K h i-(U*K) r i))).mp term
    have zs := hsing i (Finset.mem_univ i)
    nlinarith [sq_nonneg (K h i-(U*K) r i)]
  · intro he
    apply Finset.sum_eq_zero; intro r _
    by_cases hr : pi r=0
    · rw [hr,zero_mul]
    · apply mul_eq_zero_of_right
      apply Finset.sum_eq_zero; intro h _
      by_cases hh : U r h=0
      · rw [hh,zero_mul]
      · apply mul_eq_zero_of_right
        apply Finset.sum_eq_zero; intro i _
        simp [he r h i (lt_of_le_of_ne (hp.1 r) hr.symm)
          (lt_of_le_of_ne ((hu r).1 h) hh.symm)]

private theorem markov_data {s : ℕ} (R : M s) (hR : stochastic R) (noLoop : ∀ i,R i i=0)
    (lambda T t : ℝ) (hλ : 0<lambda) (ht : 0<t) (hT : t<T) :
    let U := heat R lambda (T-t)
    let K := heat R lambda t
    stochastic U ∧ stochastic K ∧ U*K=heat R lambda T ∧
      ∀ r,0<U r r ∧ ∃ h,h≠r ∧ 0<U r h ∧ K h≠K r := by
  -- The nonnegative uniformization series gives stochasticity and lower
  -- bounds from the zero- and one-jump terms. The semigroup law holds since
  -- both exponents are multiples of one matrix. Matrix.isUnit_exp ensures
  -- distinct rows of K for r and h.
  sorry

theorem strict_outgroup {s : ℕ} (pi : Root s) (R : M s) (hp : rootLaw pi)
    (hR : stochastic R) (noLoop : ∀ i,R i i=0) (lambda T t : ℝ)
    (hλ : 0<lambda) (ht : 0<t) (hT : t<T) :
    walkCells R pi lambda T t 2<walkCells R pi lambda T t 1 ∧
    walkCells R pi lambda T t 2=walkCells R pi lambda T t 3 := by
  let U := heat R lambda (T-t)
  let K := heat R lambda t
  obtain ⟨hu,hk,sem,reach⟩ := markov_data R hR noLoop lambda T t hλ ht hT
  have nonneg : 0≤energy pi U K (U*K) := Finset.sum_nonneg fun r _ =>
    mul_nonneg (hp.1 r) (Finset.sum_nonneg (fun h _ => mul_nonneg ((hu r).1 h)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  obtain ⟨r,hr⟩ : ∃ r,0<pi r := by
    by_contra! h
    have le := Finset.sum_nonpos (s:=Finset.univ) (fun i _ => h i)
    linarith [hp.2]
  have unequal : sister pi U K≠cross pi (U*K) := by
    intro eq
    have flat := (gap_vanishes_iff pi U K hp hu).mp eq
    obtain ⟨stay,h,diff,hit,rows⟩ := reach r
    apply rows; funext i
    exact (flat r h i hr hit).trans (flat r r i hr stay).symm
  have var := variance_gap pi U K hu
  unfold walkCells
  rw [←sem,all_cells pi U K hp hu hk]
  obtain ⟨gap,tie⟩ := odd_gap (sister pi U K) (cross pi (U*K)) (joint pi U K (U*K))
  exact ⟨by linarith [lt_of_le_of_ne (show cross pi (U*K)≤sister pi U K by linarith) (Ne.symm unequal)],tie⟩

theorem truncation_bound {s : ℕ} (R : M s) (pi : Root s) (hr : stochastic R) (hp : rootLaw pi)
    (lambda T t : ℝ) (hλ : 0<lambda) (ht : 0≤t) (hT : t≤T) (a b d : ℕ) :
    cellTV (walkCells R pi lambda T t)
      (cells pi (cutoff R (lambda*(T-t)) a) (cutoff R (lambda*t) b) (cutoff R (lambda*T) d)) ≤
      1-poissonCDF (lambda*(T-t)) a*poissonCDF (lambda*t) b^2*poissonCDF (lambda*T) d := by
  -- Couple the original edge Poisson counts with the four independently
  -- truncated counts on the event all cutoffs hold. Its complement has the
  -- displayed probability. Mapping tips to five categories contracts TV.
  sorry

theorem spectral_equivalence {s q : ℕ} (hs : 0<s) (hq : 0<q) (R : M s) (B : M q)
    (hr : stochastic R) (hb : stochastic B) (sr : R.transpose=R) (sb : B.transpose=B)
    (X : Spectrum s) (Y : Spectrum q) (ex : X.represents R) (ey : Y.represents B) :
    (∀ T t : ℝ,0<t → t<T → walkCells R (uniform s) 1 T t=walkCells B (uniform q) 1 T t)
      ↔ ∀ x y,X.coeff x y=Y.coeff x y := by
  -- Expand J on the wedge in distinct finite exponentials of x and y.
  -- Separate first x and then y by successively taking large-time limits.
  -- Recover the pair trace curves by putting the second duration at zero.
  sorry

theorem graph_parameters :
    (∀ i j : V,(∑ k : V,if rook i k ∧ rook k j then 1 else 0)=(if i=j then 6 else 2 : ℕ)) ∧
    (∀ i j : V,(∑ k : V,if shrikhande i k ∧ shrikhande k j then 1 else 0)=(if i=j then 6 else 2 : ℕ)) := by
  unfold rook shrikhande
  decide +kernel

theorem graph_ambiguity :
    (¬∃ e : V ≃ V, ∀ i j, rook i j ↔ shrikhande (e i) (e j)) ∧
    ∀ pi mu : Root 16,rootLaw pi → rootLaw mu → ∀ T t : ℝ,0<t → t<T →
      walkCells (relabel rook) pi 1 T t=walkCells (relabel shrikhande) mu 1 T t := by
  -- Neighbourhoods induce two triangles and a single six-cycle. Both heat
  -- kernels are equal-coefficient combinations of I,A,J. Row class counts
  -- are 1,6,9; both Cayley actions are transitive.
  sorry

theorem coordinate_product (C : List Coord) (hc : ∀ c∈C,c.good) (pi : Tuple C → ℝ)
    (hp : (∀ r,0≤pi r) ∧ ∑ r,pi r=1) (T t : ℝ) (ht : 0<t) (hT : t<T) :
    directProductCells C T t pi=productCells C T t := by
  -- For a fixed root tuple, the independent coordinate kernels multiply.
  -- Sister, cross and triple equality each factor coordinatewise. Their
  -- probabilities are root-symbol independent in a complete coordinate.
  sorry

theorem factor_at_zero (c : Coord) (hc : c.good) : c.factor 0=1 := by
  have size : (c.size:ℝ)≠0 := by have := hc.1; positivity
  simp [Coord.factor,size]

theorem factor_positive (c : Coord) (hc : c.good) (t : ℝ) : 0<c.factor t := by
  have m : (2:ℝ)≤c.size := by exact_mod_cast hc.1
  unfold Coord.factor; positivity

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

theorem curve_identifies (C D : List Coord) (hc : ∀ c∈C,c.good) (hd : ∀ d∈D,d.good)
    (same : ∀ t : ℝ,0<t → curve C t=curve D t) : C.Perm D := by
  -- Analytic continuation to C. The least positive height of a complex zero
  -- is pi/k_max. Recover each size from its abscissa and multiplicity from
  -- the zero order. Cancel all such factors, then induct on the list length.
  sorry

theorem hankel_rank (C : List Coord) (hc : ∀ c∈C,c.good) (d : ℝ) (hd : 0<d) :
    let r := (subsetRates C).card
    (∀ m,0<m → m≤r → (hankel (curve C) d m).det≠0) ∧
    (hankel (curve C) d (r+1)).det=0 := by
  -- The Hankel form is a positive weighted sum of p(x)^2 at the distinct
  -- subset-rate atoms. Nonzero degree <r cannot vanish at all of them.
  sorry

theorem finite_observations (C D : List Coord) (hc : ∀ c∈C,c.good) (hd : ∀ c∈D,c.good)
    (d : ℝ) (hpos : 0<d)
    (same : ∀ j : ℕ,j≤2*(subsetRates C).card → curve C (j*d)=curve D (j*d)) : C.Perm D := by
  apply curve_identifies C D hc hd
  -- The first singular Hankel form gives a degree-r kernel polynomial. All
  -- candidate atoms are positive in mass, hence must be roots of that
  -- polynomial. The Vandermonde system then determines all atom masses.
  sorry
end NeighbourWalk
