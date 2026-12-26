module

public import GuideDuration.Mixture

public section

namespace GuideDuration

open Finset

private lemma band_inequalities {I : Type} [Fintype I] (m x : I → ℚ)
    (law : ContrastLaw m x) (t e : ℚ) :
    0 ≤ bandMass m x t e ∧ bandMass m x t e ≤ 1 ∧
      (1+t-e) * bandMass m x t e ≤ 1 + meanContrast m x := by
  obtain ⟨pos, norm, bound⟩ := law
  unfold bandMass
  refine ⟨sum_nonneg (fun i _ => ite_nonneg (pos i) le_rfl), ?_, ?_⟩
  · refine le_trans ?_ norm.le
    apply sum_le_sum
    intro i _
    split <;> first | exact pos i | exact le_rfl
  · unfold meanContrast
    conv_rhs => rw [← norm, ← sum_add_distrib]
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    split
    next h => nlinarith only [mul_le_mul_of_nonneg_left (abs_le.mp h).1 (pos i)]
    next => nlinarith only [mul_le_mul_of_nonneg_left (abs_le.mp (bound i)).1 (pos i)]

private lemma product_bound (a b c s t u : ℚ) (ha : 0 < a) (hb : 0 < b)
    (hc : c ≤ 1) (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) (top : u ≤ 1)
    (budget : a*s + b*t + c*u ≤ 3) :
    s*t*u ≤ (3-c)^2 / (4*a*b) := by
  have lin : 2*(a*s+b*t) ≤ (3-c)*(3-u) := by
    nlinarith only [budget, mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr top)]
  have sq := pow_le_pow_left₀ (by positivity) lin 2
  have both : 16*a*b*(s*t) ≤ (3-c)^2*(3-u)^2 := by
    nlinarith only [sq, sq_nonneg (a*s-b*t)]
  have cap : u*(3-u)^2 ≤ 4 := by
    nlinarith only [mul_nonneg (sq_nonneg (1-u)) (show 0 ≤ 4-u by linarith)]
  rw [le_div_iff₀ (by positivity : 0 < 4*a*b)]
  nlinarith only [mul_le_mul_of_nonneg_left both hu,
    mul_le_mul_of_nonneg_left cap (sq_nonneg (3-c))]

/-- Largest independent probability of the reported bands under the null
that the mean contrast averaged equally over conditions is nonpositive. -/
theorem record_probability_bound {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (m x : I → ℚ) (u y : J → ℚ) (v z : K → ℚ)
    (hx : ContrastLaw m x) (hy : ContrastLaw u y) (hz : ContrastLaw v z)
    (null : meanContrast m x + meanContrast u y + meanContrast v z ≤ 0)
    (e : ℚ) (lo : 0 ≤ e) (hi : e ≤ 1/1000) :
    recordProbability m x u y v z e ≤ nullMaximum e := by
  obtain ⟨hx', _, bx⟩ := band_inequalities m x hx (430/1000) e
  obtain ⟨hy', _, by'⟩ := band_inequalities u y hy (78/1000) e
  obtain ⟨hz', top, bz⟩ := band_inequalities v z hz (-33/1000) e
  unfold recordProbability nullMaximum
  rw [show 2033/1000 + e = 3 - (967/1000 - e) by ring]
  exact product_bound _ _ _ _ _ _ (by linarith) (by linarith) (by linarith) hx' hy' hz' top
    (by linarith)

private lemma extremal_contrast (t e q : ℚ) (sup : t ≤ 1) (sep : -1 < t-e)
    (lo : 0 ≤ e) (pos : 0 ≤ q) (cap : q ≤ 1) :
    ∃ m x : Bool → ℚ, ContrastLaw m x ∧ bandMass m x t e = q ∧
      meanContrast m x = (1+t-e)*q - 1 := by
  let m : Bool → ℚ := fun i => if i then q else 1-q
  let x : Bool → ℚ := fun i => if i then t-e else -1
  refine ⟨m,x,⟨?_,?_,?_⟩,?_,?_⟩
  · intro i; cases i <;> simp [m] <;> linarith
  · simp [m]
  · intro i; cases i <;> simp [x, abs_le]; constructor <;> linarith
  · have miss : ¬ |-1-t| ≤ e := fun h => by linarith [(abs_le.mp h).1]
    simp [bandMass,m,x,miss,abs_of_nonneg lo]
  · simp [meanContrast,m,x]
    ring

theorem record_probability_attained (e : ℚ) (lo : 0 ≤ e) (hi : e ≤ 1/1000) :
    ∃ m x u y v z : Bool → ℚ, ContrastLaw m x ∧ ContrastLaw u y ∧ ContrastLaw v z ∧
      meanContrast m x + meanContrast u y + meanContrast v z = 0 ∧
      recordProbability m x u y v z e = nullMaximum e := by
  have a : 0 < 1430/1000 - e := by linarith
  have b : 0 < 1078/1000 - e := by linarith
  have d : 0 < 2033/1000 + e := by linarith
  obtain ⟨m,x,hx,px,mx⟩ := extremal_contrast (430/1000) e
    ((2033/1000+e)/(2*(1430/1000-e))) (by norm_num) (by linarith) lo
    (by positivity) ((div_le_iff₀ (by positivity)).mpr (by linarith))
  obtain ⟨u,y,hy,py,my⟩ := extremal_contrast (78/1000) e
    ((2033/1000+e)/(2*(1078/1000-e))) (by norm_num) (by linarith) lo
    (by positivity) ((div_le_iff₀ (by positivity)).mpr (by linarith))
  obtain ⟨v,z,hz,pz,mz⟩ := extremal_contrast (-33/1000) e 1
    (by norm_num) (by linarith) lo zero_le_one le_rfl
  refine ⟨m,x,u,y,v,z,hx,hy,hz,?_,?_⟩
  · have cancel (v : ℚ) (hv : 0 < v) : v * ((2033/1000+e)/(2*v)) = (2033/1000+e)/2 := by
      field_simp
    rw [mx,my,mz,show (1:ℚ) + 430/1000 = 1430/1000 by norm_num,
      show (1:ℚ) + 78/1000 = 1078/1000 by norm_num, cancel _ a, cancel _ b]
    ring
  · rw [recordProbability, px, py, pz, nullMaximum, mul_one, div_mul_div_comm]
    congr 1 <;> ring

theorem record_endpoints :
    nullMaximum 0 = 4133089/6166160 ∧ nullMaximum (1/1000) = 344763/513011 := by
  norm_num [nullMaximum]

/-- Any nonnegative rejection probability bounded below throughout the
reported bands has a corresponding false-positive lower bound. -/
theorem rejection_lower_bound (e : ℚ) (lo : 0 ≤ e) (hi : e ≤ 1/1000)
    (test : ℚ → ℚ → ℚ → ℚ) (pos : ∀ a b c, 0 ≤ test a b c)
    (q : ℚ) (band : ∀ a b c, |a-430/1000| ≤ e → |b-78/1000| ≤ e →
      |c-(-33/1000)| ≤ e → q ≤ test a b c) :
    ∃ m x u y v z : Bool → ℚ, ContrastLaw m x ∧ ContrastLaw u y ∧ ContrastLaw v z ∧
      meanContrast m x + meanContrast u y + meanContrast v z = 0 ∧
      q * nullMaximum e ≤ ∑ k, ∑ j, ∑ i, m i * u j * v k * test (x i) (y j) (z k) := by
  obtain ⟨m,x,u,y,v,z,hx,hy,hz,null,attain⟩ := record_probability_attained e lo hi
  refine ⟨m,x,u,y,v,z,hx,hy,hz,null,?_⟩
  rw [← attain, recordProbability]
  unfold bandMass
  simp only [sum_mul, mul_sum]
  refine sum_le_sum fun k _ => sum_le_sum fun j _ => sum_le_sum fun i _ => ?_
  have mass := mul_nonneg (mul_nonneg (hx.1 i) (hy.1 j)) (hz.1 k)
  have nn := mul_nonneg mass (pos (x i) (y j) (z k))
  by_cases a : |x i - 430/1000| ≤ e
  · by_cases b : |y j - 78/1000| ≤ e
    · by_cases c : |z k - (-33/1000)| ≤ e
      · rw [ite_eq_left a, ite_eq_left b, ite_eq_left c, mul_comm q]
        exact mul_le_mul_of_nonneg_left (band _ _ _ a b c) mass
      · simpa only [ite_eq_right c, mul_zero] using nn
    · simpa only [ite_eq_right b, mul_zero, zero_mul] using nn
  · simpa only [ite_eq_right a, zero_mul, mul_zero] using nn

end GuideDuration
