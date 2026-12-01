module
public import ClockTree.Defs
public noncomputable section
namespace ClockTree
open MeasureTheory Set Filter
open scoped BigOperators Topology

theorem joint_density {n d : ℕ} (T : Tree n) (G : Measure (Clock n)) (hG : clockLaw T G) :
    incrementMixture (d:=d) T G=volume.withDensity (incDensity T G) := by
  -- For each positive clock, write each independent normal increment against
  -- Lebesgue measure; Tonelli interchanges the nonnegative mixture and volume.
  sorry

theorem tip_density {n d : ℕ} (hn : 2≤n) (T : Tree n) (hT : full T)
    (G : Measure (Clock n)) (hg : clockLaw T G) (root : Fin d → ℝ) :
    tipLaw T G root=volume.withDensity (tipDensity T G root) := by
  -- Every pendant variance is positive, hence the conditional tip covariance
  -- is positive definite. Push conditional Gaussian increments through tipSum
  -- and then use Tonelli on the nonnegative joint density across traits.
  sorry

theorem tip_transform {n d : ℕ} (T : Tree n) (G : Measure (Clock n)) (hG : clockLaw T G)
    (root : Fin d → ℝ) (t : Fin d → Fin n → ℝ) :
    ‖tipFourier (tipLaw T G root) t‖=observed T G t := by
  -- Pull the test exponential back to independent edge increments and apply
  -- their normal characteristic functions; the root translation has norm one.
  sorry

theorem scalar_fork (a b : ℝ) : scalarPoly ((a+b)^2/2) (a^2/2) (b^2/2)=0 := by
  unfold scalarPoly; ring

theorem invisible_nonzero : scalarPoly 1 1 1=-3 := by norm_num [scalarPoly]

theorem planar_fork (r a b : ℝ) (hr : 0<r) (ha : 0<a) (hb : 0<b)
    (ab : |a-b|<r) (rs : r<a+b) :
    ∃ x y : ℝ, x^2+y^2=a^2 ∧ (r-x)^2+y^2=b^2 := by
  let x := (r^2+a^2-b^2)/(2*r)
  have terms : 0<((a+b)^2-r^2)*(r^2-(a-b)^2) := by
    apply mul_pos
    · nlinarith [mul_pos (sub_pos.mpr rs) (show 0<a+b+r by linarith)]
    · obtain ⟨h1,h2⟩ := abs_lt.mp ab
      nlinarith [mul_pos (show 0<r-(a-b) by linarith) (show 0<r+(a-b) by linarith)]
  have factor : 4*r^2*(a^2-x^2)=((a+b)^2-r^2)*(r^2-(a-b)^2) := by
    dsimp [x]; field_simp [hr.ne']; ring
  have hy : 0≤a^2-x^2 := by
    by_contra! h; nlinarith [mul_neg_of_pos_of_neg (show 0<4*r^2 by positivity) h]
  refine ⟨x,Real.sqrt (a^2-x^2),?_,?_⟩
  · rw [Real.sq_sqrt hy]; ring
  · rw [Real.sq_sqrt hy]; dsimp [x]; field_simp [hr.ne']; ring

theorem planar_open_image {n : ℕ} (T : Tree n) (hf : full T) (hn : 2≤n)
    (q : {C // C∈edges T} → ℝ) (box : ∀ e,(2:ℝ)/5<q e ∧ q e<3/5) :
    ∃ t : Fin 2 → Fin n → ℝ, ∀ e, query t e.1=q e := by
  -- Each length sqrt(2*q e) is in (sqrt(4/5),sqrt(6/5)), so the local
  -- triangle inequalities are strict. Recursively rotate the planar_fork
  -- construction to the chosen parent direction on both root subtrees.
  sorry

theorem tilted_hessian {n : ℕ} (T : Tree n) (hf : full T) (hn : 2≤n)
    (G : Measure (Clock n)) (hg : clockLaw T G) (i j : Fin n) :
    let f := fun s t : ℝ => Real.log (observed T G (probe2 (s • impulse i+t • impulse j)))
    -(deriv (fun s => deriv (f s) 0) 0) = K T (tiltedMeans T G) i j ∧
    ∀ C∈edges T,0<tiltedMeans T G C := by
  -- Every exponent in tilt has a strictly positive coefficient. Dominated
  -- differentiation at zero gives the normalized tilted covariance.
  sorry

theorem two_identifies {n : ℕ} (hn : 2≤n) (T U : Tree n) (hT : full T) (hU : full U)
    (G H : Measure (Clock n)) (hG : clockLaw T G) (hH : clockLaw U H)
    (same : ∀ t : Fin 2 → Fin n → ℝ, observed T G t=observed U H t) :
    edges T=edges U ∧ G=H := by
  -- tilted_hessian gives the common rooted covariance kernel. Threshold
  -- off-diagonal ancestor depths to recover the clades. On those clades
  -- planar_open_image yields transform equality on an open positive box;
  -- analytic continuation and uniqueness of the Laplace transform finish.
  sorry

theorem tip_laws_identify {n : ℕ} (hn : 2≤n) (T U : Tree n) (hT : full T) (hU : full U)
    (G H : Measure (Clock n)) (hG : clockLaw T G) (hH : clockLaw U H)
    (root root' : Fin 2 → ℝ) (same : tipLaw T G root=tipLaw U H root') :
    edges T=edges U ∧ G=H := by
  apply two_identifies hn T U hT hU G H hG hH
  intro t
  rw [←tip_transform T G hG root t,same,tip_transform U H hH root' t]

theorem scalar_obstruction {n : ℕ} (hn : 3≤n) (T : Tree n) (hT : full T) :
    ∃ G H : Measure (Clock n), clockLaw T G ∧ clockLaw T H ∧ smoothLaw T G ∧
      smoothLaw T H ∧ G≠H ∧ ∀ t : Fin 1 → Fin n → ℝ, observed T G t=observed T H t := by
  -- At a nonroot fork apply P(partial) to a compact smooth bump. Repeated
  -- integration by parts multiplies its transform by scalarPoly. The value
  -- in invisible_nonzero ensures the perturbation is nonzero.
  sorry

theorem two_tip_scalar (T U : Tree 2) (hT : full T) (hU : full U)
    (G H : Measure (Clock 2)) (hG : clockLaw T G) (hH : clockLaw U H)
    (same : ∀ t : Fin 1 → Fin 2 → ℝ, observed T G t=observed U H t) :
    edges T=edges U ∧ G=H := by
  -- The only two clades are the two singletons, whose squared probe values
  -- independently span the nonnegative quadrant.
  sorry

theorem finite_scalar_identifies {n : ℕ} (hn : 2≤n) (T U : Tree n) (hT : full T) (hU : full U)
    (G H : Measure (Clock n)) (hG : clockLaw T G) (hH : clockLaw U H)
    (fg : ∃ S : Finset (Clock n), G ((S : Set (Clock n))ᶜ)=0)
    (fh : ∃ S : Finset (Clock n), H ((S : Set (Clock n))ᶜ)=0)
    (same : ∀ t : Fin 1 → Fin n → ℝ, observed T G t=observed U H t) :
    edges T=edges U ∧ G=H := by
  -- Choose a common line outside every quadratic zero set for distinct atom
  -- covariances. Sort the exponents there, recover coefficients one at a
  -- time by taking limits at infinity, then invert rooted covariance depths.
  sorry

theorem independent_ratio (hi hj hv : ℝ) (hi0 : 0<hi) (hj0 : 0<hj) (hv0 : 0<hv) :
    Real.sqrt ((hv*hi)*(hv*hj)/(hi*hj))=hv := by
  have e : (hv*hi)*(hv*hj)/(hi*hj)=hv^2 := by field_simp [hi0.ne',hj0.ne']; ring
  rw [e,Real.sqrt_sq hv0.le]

theorem independent_identifies {n : ℕ} (hn : 2≤n) (T U : Tree n) (hT : full T) (hU : full U)
    (G H : Measure (Clock n)) (hG : clockLaw T G) (hH : clockLaw U H)
    (pg : productLaw T G) (ph : productLaw U H)
    (same : ∀ t : Fin 1 → Fin n → ℝ, observed T G t=observed U H t) :
    edges T=edges U ∧ G=H := by
  -- Factor independence in three probes; independent_ratio extracts the
  -- ancestral transform. Threshold its negative logarithms to recover
  -- topology; child/parent ratios determine every marginal transform.
  sorry

theorem calendar_difference (x y rest : ℝ) :
    ((x+y)^2+rest)/2-(x^2+y^2+rest)/2=x*y := by ring

theorem child_inverse (s v : ℝ) (positive : 0<s^2-4*v) :
    let x := (s+Real.sqrt (s^2-4*v))/2
    let y := (s-Real.sqrt (s^2-4*v))/2
    x+y=s ∧ x*y=v ∧ x≠y := by
  dsimp
  have hsq := Real.sq_sqrt positive.le
  have hn := Real.sqrt_pos.mpr positive
  refine ⟨by ring,?_,?_⟩ <;> nlinarith

theorem ranked_open_image {n : ℕ} (hn : 2≤n) (s : Fin (n-1) → Cut n) (hs : ranked s) :
    ∃ V : Set (Fin (n-1) → ℝ), IsOpen V ∧ V.Nonempty ∧
      (∀ z∈V,∀ h,0<z h) ∧ ∀ z∈V, ∃ t : Fin n → ℝ, ∀ h,epochQuery (s h) t=z h := by
  -- Avoid finitely many equal-child hyperplanes. Keep root total fixed.
  -- Continue child_inverse in chronological order through distinct roots.
  sorry

theorem ranked_identifies {n : ℕ} (hn : 2≤n) (s t : Fin (n-1) → Cut n)
    (hs : ranked s) (ht : ranked t) (G H : Measure (Fin (n-1) → ℝ))
    (hG : epochLaw (n:=n) G) (hH : epochLaw (n:=n) H)
    (same : ∀ u,calendar s G u=calendar t H u) : s=t ∧ G=H := by
  -- Pair-difference probes strictly order all MRCA events because each
  -- increment is positive. With cuts recovered, apply ranked_open_image
  -- and multivariate Laplace uniqueness to identify the epoch law.
  sorry

theorem date_rescaling (time total : ℝ) (h : 0<time) : time*(total/time)=total := by
  field_simp [h.ne']

theorem score_budget {B H : ℕ} (f : Fin B → Fin H → ℝ) (w : Fin H → ℝ)
    (positive : ∀ b,0<mix f w b) : ∑ h,w h*score f w h=B := by
  unfold score; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  calc
    _ = ∑ b : Fin B, mix f w b / mix f w b := by
      apply Finset.sum_congr rfl; intro b _
      rw [mix,Finset.sum_div]; apply Finset.sum_congr rfl; intro h _; ring
    _ = B := by simp [fun b => (positive b).ne']

theorem likelihood_gap {B H : ℕ} (f : Fin B → Fin H → ℝ) (p w : Fin H → ℝ)
    (hw : simplex w) (pm : ∀ b,0<mix f p b) (wm : ∀ b,0<mix f w b)
    (M : ℝ) (upper : ∀ h,score f p h≤M) : logLik f w-logLik f p≤M-B := by
  unfold logLik
  rw [←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ b : Fin B, (mix f w b/mix f p b-1) := by
      apply Finset.sum_le_sum; intro b _
      rw [←Real.log_div (wm b).ne' (pm b).ne']
      exact Real.log_le_sub_one_of_pos (div_pos (wm b) (pm b))
    _ = (∑ h,w h*score f p h)-B := by
      rw [Finset.sum_sub_distrib]; unfold score; simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]; simp [mix,Finset.sum_div,mul_div_assoc]
    _ ≤ M-B := by
      apply sub_le_sub_right
      calc
        _ ≤ ∑ h,w h*M := Finset.sum_le_sum (fun h _ => mul_le_mul_of_nonneg_left (upper h) (hw.1 h))
        _ = M := by rw [←Finset.sum_mul,hw.2,one_mul]

private theorem mixture_positive {B H : ℕ} (f : Fin B → Fin H → ℝ) (p : Fin H → ℝ)
    (hp : simplex p) (hf : ∀ b h,0<f b h) (b : Fin B) : 0<mix f p b := by
  obtain ⟨h, hh⟩ : ∃ h, 0 < p h := by
    by_contra! h
    have z : ∑ i, p i ≤ 0 := Finset.sum_nonpos (fun i _ => h i)
    linarith [hp.2]
  apply lt_of_lt_of_le (mul_pos hh (hf b h))
  exact Finset.single_le_sum (f := fun h => p h*f b h)
    (fun i _ => mul_nonneg (hp.1 i) (hf b i).le) (Finset.mem_univ h)

theorem likelihood_optimality {B H : ℕ} (f : Fin B → Fin H → ℝ) (p : Fin H → ℝ)
    (hp : simplex p) (hf : ∀ b h,0<f b h) :
    (∀ w,simplex w → logLik f w≤logLik f p) ↔ ∀ h,score f p h≤B := by
  constructor
  · intro opt h
    -- Along p(t)=(1-t)p+t*e_h every term is log((1-t)m_b+t*f_bh).
    -- Its right derivative at zero is f_bh/m_b-1. Apply the right-sided
    -- derivative inequality at the global maximum and sum over blocks.
    sorry
  · intro scores w hw
    have h := likelihood_gap f p w hw (mixture_positive f p hp hf)
      (mixture_positive f w hw hf) B scores
    linarith
end ClockTree
