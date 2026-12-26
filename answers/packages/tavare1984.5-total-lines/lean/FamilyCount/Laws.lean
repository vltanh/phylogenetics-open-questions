module
public import FamilyCount.Defs
public noncomputable section
namespace FamilyCount
open scoped BigOperators

theorem mark_pgf (qs : List ℝ) (b : ℕ) (z : ℝ) :
    markAverage qs (fun k => z^(b+k)) = z^b*(qs.map (fun q => 1-q+q*z)).prod := by
  induction qs generalizing b with
  | nil => simp [markAverage]
  | cons q qs ih =>
    simp only [markAverage,List.map_cons,List.prod_cons]
    have hs : (fun k : ℕ => z^(b+(k+1))) = fun k => z^((b+1)+k) := by
      funext k; congr 1; omega
    rw [ih b,hs,ih (b+1),pow_succ];ring

theorem identity (qs : List ℝ) :
    markAverage qs (fun k => if k=0 then 1 else 0) = (qs.map (fun q => 1-q)).prod := by
  have zero : ∀ l : List ℝ, markAverage l (fun _ => 0) = 0 := by
    intro l; induction l with
    | nil => rfl
    | cons q l ih => simp [markAverage,ih]
  induction qs with
  | nil => simp [markAverage]
  | cons q qs ih => simp [markAverage,ih,zero]

private theorem mark_affine (qs : List ℝ) (b : ℝ) :
    markAverage qs (fun k => b+(k:ℝ)) = b+qs.sum := by
  induction qs generalizing b with
  | nil => simp [markAverage]
  | cons q qs ih =>
    simp only [markAverage,List.sum_cons]
    have h : (fun k : ℕ => b+((k+1:ℕ):ℝ)) = fun k : ℕ => (b+1)+(k:ℝ) := by
      funext k;push_cast;ring
    rw [ih b,h,ih (b+1)];ring

theorem mean_loss (qs : List ℝ) :
    (qs.length:ℝ) - markAverage qs (fun k => (k:ℝ)) = futureLoss qs := by
  have h := mark_affine qs 0
  simp only [zero_add] at h
  rw [h]
  clear h
  induction qs with
  | nil => simp [futureLoss]
  | cons q qs ih => simp [futureLoss] at ih ⊢; linarith

theorem coupling_lower {Ω : Type*} [Fintype Ω] (p x y : Ω → ℝ) (hp : ∀ i, 0 ≤ p i) :
    (∑ i, p i*x i) - (∑ i, p i*y i) ≤ ∑ i, p i*|x i-y i| := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => by
    simpa [mul_sub] using mul_le_mul_of_nonneg_left (le_abs_self (x i-y i)) (hp i)

theorem monotone_coupling {Ω : Type*} [Fintype Ω] (p x y : Ω → ℝ) (h : ∀ i, y i ≤ x i) :
    (∑ i, p i*|x i-y i|) = (∑ i, p i*x i) - ∑ i, p i*y i := by
  rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl
  intro i _; rw [abs_of_nonneg (sub_nonneg.mpr (h i)),mul_sub]

theorem mean_displacement (a : ℕ → ℝ) (future : ℕ → List ℝ) (n : ℕ) :
    (∑ b ∈ Finset.range n, a b*((future b).length -
      markAverage (future b) (fun k => (k:ℝ)))) =
    ∑ b ∈ Finset.range n, a b*futureLoss (future b) := by
  apply Finset.sum_congr rfl
  intro b _;rw [mean_loss]

theorem pair_identity (θ t : ℝ) (hθ : 0 ≤ θ) :
    (1-Real.exp (-(rate θ 2)*t))*(1-freeze θ 2) =
      (1-Real.exp (-(1+θ)*t))/(1+θ) := by
  have h : rate θ 2=1+θ := by unfold rate;norm_num <;> ring
  rw [h];unfold freeze;norm_num <;> field_simp <;> ring

theorem rate_factor (θ : ℝ) (k : ℕ) :
    rate θ (k+3)-rate θ 2 = ((k:ℝ)+1)*(k+4+θ)/2 := by
  unfold rate;push_cast;ring

theorem moment_closed (θ : ℝ) (hθ : 0 ≤ θ) (k : ℕ) :
    moment k θ = ((k:ℝ)+2)*(k+1)*(θ+2)*(θ+3)/
      (2*(θ+k+2)*(θ+k+3)) := by
  induction k with
  | zero => simp [moment];field_simp <;> ring
  | succ k ih =>
    rw [show moment (k+1) θ = moment k θ * (rate θ (k+3)/(rate θ (k+3)-rate θ 2)) by
      simp only [moment,Finset.prod_range_succ]]
    rw [ih,rate_factor]
    unfold rate
    push_cast
    field_simp <;> first | positivity | ring

theorem asymptotic_coefficient (θ : ℝ) (hθ : 0 ≤ θ) (k : ℕ) :
    (1-freeze θ 2)*moment k θ = prefactor (k+2) θ := by
  rw [moment_closed θ hθ];unfold freeze prefactor;push_cast
  field_simp <;> first | positivity | ring

theorem mixture_error (z u d T : ℝ) (hz : 0<z) (hu : 0≤u) (huT : u≤T)
    (hd : |d|≤1) : |u/(z+u)*d| ≤ T/(z+T) := by
  have h₁ : 0<z+u := by linarith
  have h₂ : 0<z+T := by linarith
  rw [abs_mul,abs_of_nonneg (div_nonneg hu h₁.le)]
  calc
    _ ≤ u/(z+u)*1 := mul_le_mul_of_nonneg_left hd (div_nonneg hu h₁.le)
    _ ≤ T/(z+T) := by rw [mul_one, div_le_div_iff₀ h₁ h₂];nlinarith [mul_nonneg hz.le (sub_nonneg.mpr huT)]

theorem geometric_certificate (mass r : ℝ) (h : 0≤r) (hr : r<1) (a : ℕ → ℝ)
    (hbound : ∀ k, a k ≤ mass*r^k) (ha : Summable a) (hm : 0 ≤ mass) :
    ∑' k, a k ≤ mass/(1-r) := by
  have hnorm : ‖r‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg h] using hr
  have geom := summable_geometric_of_norm_lt_one hnorm
  calc
    _ ≤ ∑' k : ℕ, mass*r^k := ha.tsum_le_tsum hbound (geom.mul_left mass)
    _ = mass/(1-r) := by rw [tsum_mul_left,tsum_geometric_of_norm_lt_one hnorm,div_eq_mul_inv]

end FamilyCount
