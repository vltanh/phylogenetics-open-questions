module

public import BoundaryTrees.Freedom
public import BoundaryTrees.Scale

set_option autoImplicit false

@[expose] public section

namespace BoundaryTrees
noncomputable section
open Finset

variable {m : Model} {a b t r : Spectrum} {h j k : Character}

lemma volume_pos (u : positiveNormalized a) : 0 < volume a :=
  mul_pos (mul_pos (u.2 _) (u.2 _)) (u.2 _)

lemma volume_order (a : Spectrum) (i : h ≠ 0) (v : j ≠ 0) (w : k ≠ 0)
    (x : h ≠ j) (y : h ≠ k) (z : j ≠ k) : volume a = a h * a j * a k := by
  have u : (univ.erase (0 : Character)) =
      ({(1,0), (0,1), (1,1)} : Finset Character) := by decide
  have f : (univ.erase (0 : Character)) = {h, j, k} := by
    ext d
    simp only [mem_erase, mem_univ, and_true, mem_insert, mem_singleton]
    exact ⟨char_cases _ _ _ _ i v w x y z, by rintro (rfl|rfl|rfl) <;> assumption⟩
  have e := congrArg (fun s : Finset Character => ∏ g ∈ s, a g) (u.symm.trans f)
  have ne : (1, 0) ≠ ((0, 1) : Character) := by decide
  have nf : (1, 0) ≠ ((1, 1) : Character) := by decide
  have ng : (0, 1) ≠ ((1, 1) : Character) := by decide
  simpa [volume, x, y, z, ne, nf, ng, mul_assoc] using e

lemma rate_eval (u : positiveNormalized a) (i : h ≠ 0) (v : j ≠ 0) (w : k ≠ 0)
    (x : h ≠ j) (y : h ≠ k) (z : j ≠ k) : rateFactor a h = a j * a k / a h := by
  rw [rateFactor, ite_eq_right i, volume_order a i v w x y z]
  have := u.2 h
  field_simp

lemma from_eval (u : positiveNormalized t) (i : h ≠ 0) (v : j ≠ 0) (w : k ≠ 0)
    (x : h ≠ j) (y : h ≠ k) (z : j ≠ k) : fromFactors t h = Real.sqrt (t j * t k) := by
  rw [fromFactors, ite_eq_right i, volume_order t i v w x y z]
  have := u.2 h
  congr 1
  field_simp

lemma rates_pos (u : positiveNormalized a) : positiveNormalized (rateFactor a) := by
  refine ⟨by simp [rateFactor],fun d => ?_⟩
  have := volume_pos u
  have := u.2 d
  unfold rateFactor
  split <;> positivity

lemma from_pos (u : positiveNormalized t) : positiveNormalized (fromFactors t) := by
  refine ⟨by simp [fromFactors],fun d => ?_⟩
  have := volume_pos u
  have := u.2 d
  unfold fromFactors
  split <;> positivity

lemma shape_of_eq {f : Spectrum} (u : modelEqualities m a)
    (w : ∀ h k : Character, h ≠ 0 → k ≠ 0 → a h = a k → f h = f k) :
    modelEqualities m f := by
  cases m with
  | JC => exact fun h k i j => w _ _ i j (u h k i j)
  | K2P => exact fun h k i j => w _ _ (upper_ne i) (upper_ne j) (u h k i j)
  | K3P => trivial

lemma rate_shape (u : modelEqualities m a) : modelEqualities m (rateFactor a) :=
  shape_of_eq u fun _ _ i j e => by simp only [rateFactor,ite_eq_right i,ite_eq_right j,e]

lemma from_shape (u : modelEqualities m t) : modelEqualities m (fromFactors t) :=
  shape_of_eq u fun _ _ i j e => by simp only [fromFactors,ite_eq_right i,ite_eq_right j,e]

lemma from_rate (u : positiveNormalized a) : fromFactors (rateFactor a) = a := by
  funext d
  by_cases i : d = 0
  · simp [fromFactors,i,u.1]
  obtain ⟨j,k,v,w,x,y,z⟩ := nz_chars d i
  rw [from_eval (rates_pos u) i v w x y z, rate_eval u v i w x.symm z y,
    rate_eval u w i v y.symm z.symm x]
  have := u.2 j
  have := u.2 k
  convert Real.sqrt_sq (u.2 d).le using 2
  field_simp

lemma rate_from (u : positiveNormalized t) : rateFactor (fromFactors t) = t := by
  funext d
  by_cases i : d = 0
  · simp [rateFactor,i,u.1]
  obtain ⟨j,k,v,w,x,y,z⟩ := nz_chars d i
  rw [rate_eval (from_pos u) i v w x y z, from_eval u i v w x y z,
    from_eval u v i w x.symm z y,from_eval u w i v y.symm z.symm x,
    ← Real.sqrt_mul (mul_pos (u.2 d) (u.2 k)).le,
    show t d * t k * (t d * t j) = (t d)^2 * (t j * t k) by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (u.2 d).le]
  exact mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (mul_pos (u.2 j) (u.2 k))).ne'

lemma factors_bound {x y : ℝ} (u : x ≤ 1) (p : 0 ≤ y) (v : y ≤ 1) : x*y ≤ 1 :=
  (mul_le_mul_of_nonneg_right u p).trans ((one_mul y).le.trans v)

lemma allowed_rates (u : positiveNormalized a) (e : modelEqualities m a) :
    allowed m true a ↔ unitBounded (rateFactor a) := by
  constructor
  · intro g d
    by_cases i : d = 0
    · simp [rateFactor,i]
    obtain ⟨j,k,v,w,x,y,z⟩ := nz_chars d i
    rw [rate_eval u i v w x y z,div_le_one (u.2 _)]
    exact (g.2.2.2 d j k i v w x y z).2 rfl
  intro g
  have l : unitBounded a := by
    intro d
    by_cases i : d = 0
    · exact (i ▸ u.1 : a d = 1).le
    obtain ⟨j,k,v,w,x,y,z⟩ := nz_chars d i
    have f := from_eval (rates_pos u) i v w x y z
    rw [from_rate u] at f
    rw [f]
    exact Real.sqrt_le_one.mpr (factors_bound (g j) ((rates_pos u).2 k).le (g k))
  refine ⟨u,l,e,fun d j k i v w x y z => ?_⟩
  have f := g d
  rw [rate_eval u i v w x y z,div_le_one (u.2 d)] at f
  exact ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr (l j)) (sub_nonneg.mpr (l k))],fun _ => f⟩

lemma norm_mul (u : positiveNormalized a) (v : positiveNormalized b) :
    positiveNormalized (a*b) :=
  ⟨by simp [u.1,v.1], fun d => mul_pos (u.2 d) (v.2 d)⟩

lemma rate_mul (a b : Spectrum) : rateFactor (a*b) = rateFactor a * rateFactor b := by
  funext d
  by_cases i : d = 0
  · simp [rateFactor,i]
  simp only [rateFactor,ite_eq_right i,volume,Pi.mul_apply,mul_pow,div_eq_mul_inv,mul_inv_rev]
  ring

lemma shape_mul (u : modelEqualities m a) (v : modelEqualities m b) :
    modelEqualities m (a*b) := by
  cases m with
  | JC => exact fun h k i j => by simp only [Pi.mul_apply,u h k i j,v h k i j]
  | K2P => exact fun h k i j => by simp only [Pi.mul_apply,u h k i j,v h k i j]
  | K3P => trivial

lemma cont_mul (u : allowed m true a) (v : allowed m true b) : allowed m true (a*b) := by
  rw [allowed_rates (norm_mul u.1 v.1) (shape_mul u.2.2.1 v.2.2.1),rate_mul]
  exact fun d => factors_bound ((allowed_rates u.1 u.2.2.1).mp u d)
      ((rates_pos v.1).2 d).le ((allowed_rates v.1 v.2.2.1).mp v d)

lemma inv_pos_norm (p : positiveNormalized r) : positiveNormalized (inverse r) :=
  ⟨by simp [inverse,p.1],fun d => inv_pos.mpr (p.2 d)⟩

lemma inv_equal (e : modelEqualities m r) : modelEqualities m (inverse r) :=
  shape_of_eq e fun _ _ _ _ f => congrArg Inv.inv f

lemma cap_pos (p : positiveNormalized r) : positiveNormalized (cap r) :=
  ⟨by simp [cap,p.1],fun d => lt_min zero_lt_one (p.2 d)⟩

lemma peak_rate (p : positiveNormalized r) : rateFactor (peak r) = cap (rateFactor r) :=
  rate_from (cap_pos (rates_pos p))

lemma peak_allowed (p : positiveNormalized r) (e : modelEqualities m r) :
    allowed m true (peak r) := by
  have f : modelEqualities m (cap (rateFactor r)) :=
    shape_of_eq (rate_shape e) fun _ _ _ _ g => congrArg (min 1) g
  apply (allowed_rates (from_pos (cap_pos (rates_pos p))) (from_shape f)).mpr
  change unitBounded (rateFactor (peak r))
  rw [peak_rate p]
  exact fun _ => min_le_left ..

lemma rate_inv (r : Spectrum) : rateFactor (inverse r) = inverse (rateFactor r) := by
  funext d
  by_cases i : d = 0
  · simp [inverse,rateFactor,i]
  simp only [rateFactor,inverse,ite_eq_right i,volume,inv_pow,div_eq_mul_inv,mul_inv_rev]
  ring

lemma cap_inv_mul {x : ℝ} (p : 0 < x) : min 1 x = x * min 1 x⁻¹ := by
  rw [mul_min_of_nonneg _ _ p.le,mul_one,mul_inv_cancel₀ p.ne',min_comm]

lemma peak_pair (p : positiveNormalized r) (e : modelEqualities m r) :
    splitPair m true r (peak r) (peak (inverse r)) := by
  have a := peak_allowed p e
  have b := peak_allowed (inv_pos_norm p) (inv_equal e)
  refine ⟨a,b,?_⟩
  have v : rateFactor (peak r) = rateFactor (r * peak (inverse r)) := by
    rw [peak_rate p,rate_mul,peak_rate (inv_pos_norm p),rate_inv]
    exact funext fun d => cap_inv_mul ((rates_pos p).2 d)
  have f := congrArg fromFactors v
  rw [from_rate a.1,from_rate (norm_mul p b.1)] at f
  exact fun d => congrFun f d

lemma divide_peak (p : positiveNormalized r) (e : modelEqualities m r)
    (v : splitPair m true r a b) : allowed m true (a / peak r) := by
  have c := peak_allowed p e
  have u : positiveNormalized (a / peak r) :=
    ⟨by simp [v.1.1.1,c.1.1],fun d => div_pos (v.1.1.2 d) (c.1.2 d)⟩
  apply (allowed_rates u (quotient_shape v.1.2.2.1 c.2.2.1 (fun _ => rfl))).mpr
  change unitBounded (rateFactor (a * inverse (peak r)))
  rw [rate_mul,rate_inv,peak_rate p]
  intro d
  change rateFactor a d * (min 1 (rateFactor r d))⁻¹ ≤ 1
  rw [← div_eq_mul_inv,div_le_one (lt_min zero_lt_one ((rates_pos p).2 d))]
  refine le_min ((allowed_rates v.1.1 v.1.2.2.1).mp v.1 d) ?_
  have f : a = r*b := funext v.2.2
  rw [f,rate_mul,Pi.mul_apply]
  exact mul_le_of_le_one_right ((rates_pos p).2 d).le
    ((allowed_rates v.2.1.1 v.2.1.2.2.1).mp v.2.1 d)

lemma peak_all (p : positiveNormalized r) (e : modelEqualities m r) :
    splitPair m true r a b ↔
      ∃! c, allowed m true c ∧ a = peak r * c ∧ b = peak (inverse r) * c := by
  have f := peak_pair p e
  constructor
  · intro v
    refine ⟨a / peak r,⟨divide_peak p e v,?_,?_⟩,?_⟩
    · funext d
      exact (mul_div_cancel₀ _ (f.1.1.2 d).ne').symm
    · funext d
      simp only [Pi.mul_apply,Pi.div_apply, v.2.2 d,f.2.2 d]
      have := p.2 d
      have := f.2.1.1.2 d
      field_simp
    · rintro c ⟨_,g,_⟩
      funext d
      simp only [Pi.div_apply,g,Pi.mul_apply]
      exact (eq_div_iff (f.1.1.2 d).ne').mpr (mul_comm ..)
  · rintro ⟨c,⟨g,rfl,rfl⟩,_⟩
    exact ⟨cont_mul f.1 g,cont_mul f.2.1 g,
      fun d => by simp only [Pi.mul_apply,f.2.2 d,mul_assoc]⟩

/-- `thm:factors` The continuous-time boundary has a greatest compatible pair.
Every compatible pair has a unique common attenuation from this pair. -/
theorem Proof.factors (m : Model) (r : Spectrum) (p : positiveNormalized r)
    (e : modelEqualities m r) :
    greatestPair m true r (peak r) (peak (inverse r)) ∧
    ∀ a b, splitPair m true r a b ↔
      ∃! c, allowed m true c ∧ a = peak r * c ∧ b = peak (inverse r) * c := by
  have f := peak_pair p e
  refine ⟨⟨f,?_⟩,fun _ _ => peak_all p e⟩
  intro a b v d
  obtain ⟨c,⟨g,rfl,rfl⟩,_⟩ := (peak_all p e).mp v
  exact ⟨mul_le_of_le_one_right (f.1.1.2 d).le (g.2.1 d),
    mul_le_of_le_one_right (f.2.1.1.2 d).le (g.2.1 d)⟩

end
end BoundaryTrees
