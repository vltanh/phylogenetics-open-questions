module
public import NJBoundary.Defs
public section
namespace NJBoundary

theorem pendant_invariance (m d ra rb bi bj total : ℝ) :
    qValue m (d+bi+bj) (ra+(m-2)*bi+total) (rb+(m-2)*bj+total) =
      qValue m d ra rb - 2*total := by
  unfold qValue
  ring

theorem strict_cherry (m : ℝ) (hm : 4 < m) :
    -2*(m-2) < -4 ∧ -2*(m-2) < -2 := by
  constructor <;> linarith

theorem first_bad_legal {V : Type*} (x : V) (p : List (Choice V)) (h : legal x p) :
    legal x (firstBad p) := by
  induction p with
  | nil => trivial
  | cons c t ih =>
    obtain ⟨rows, tail⟩ := h
    cases hc : c.compatible with
    | false => simpa [firstBad, hc, legal] using rows
    | true => simpa [firstBad, hc, legal] using And.intro rows (ih tail)

theorem first_bad_detects {V : Type*} (p : List (Choice V)) :
    hasBad (firstBad p) ↔ hasBad p := by
  induction p with
  | nil => rfl
  | cons c t ih => cases hc : c.compatible <;> simp [firstBad, hasBad, hc, ih]

theorem frontier_bound (upper remaining truth : ℝ) (witness : truth ≤ upper)
    (cover : truth = upper ∨ remaining ≤ truth) :
    min upper remaining ≤ truth ∧ truth ≤ upper := by
  constructor
  · rcases cover with h | h
    · rw [h]
      exact min_le_left _ _
    · exact le_trans (min_le_right _ _) h
  · exact witness

theorem merge_barycenter (a b pa pb pz dab : ℝ) :
    ((a-pa-pz)+(b-pb-pz)-dab)/2 =
      (a+b)/2 - ((pa+pb+dab)/2) - pz := by ring

theorem disjoint_norm_add {I : Type*} [Fintype I] (k u : I → ℝ) (c : ℝ)
    (disjoint : ∀ i, k i * u i = 0) :
    squaredNorm (fun i => k i+c*u i) = squaredNorm k+c^2*squaredNorm u := by
  unfold squaredNorm
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  calc
    (k i+c*u i)^2 = (k i)^2+c^2*(u i)^2+(2*c)*(k i*u i) := by ring
    _ = _ := by rw [disjoint]; ring

theorem norm_decomposition (c all joined : ℝ) :
    c+(all-joined)+(1/2:ℝ)^2*joined = normAt c all joined := by
  unfold normAt
  ring

theorem norm_range (c v j : ℝ) (hj : 0 ≤ j) (hjv : j ≤ v) :
    c+v/4 ≤ normAt c v j ∧ normAt c v j ≤ c+v := by
  unfold normAt
  constructor <;> linarith

theorem bin_correction (q d h eps : ℝ) (hlo : d ≤ q) (hhi : q-d ≤ h)
    (herr : h ≤ eps*d) : d ≤ q ∧ q ≤ (1+eps)*d := by
  exact ⟨hlo, by nlinarith⟩

theorem bin_bracket (m d dplus eps : ℝ) (hd : 0 < d) (hle : d ≤ dplus)
    (hr : dplus ≤ (1+eps)*d) :
    m^2/dplus ≤ m^2/d ∧ m^2/d ≤ (1+eps)*(m^2/dplus) := by
  have hdplus : 0 < dplus := lt_of_lt_of_le hd hle
  constructor
  · exact div_le_div_of_nonneg_left (sq_nonneg m) hd hle
  · rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hd hdplus).2
    nlinarith [mul_nonneg (sq_nonneg m) (sub_nonneg.mpr hr)]

theorem union_lower (final prior rho : ℝ)
    (hold : ∀ r, r < final → r < prior → r ≤ rho) : min final prior ≤ rho := by
  by_contra! h
  let r := (rho+min final prior)/2
  have hm : r < min final prior := by dsimp [r]; linarith
  have hr := hold r (lt_of_lt_of_le hm (min_le_left _ _))
    (lt_of_lt_of_le hm (min_le_right _ _))
  dsimp [r] at hr
  linarith

theorem final_exact (final prior rho : ℝ) (early : final < prior)
    (safe : min final prior ≤ rho) (witness : rho ≤ final) : rho = final := by
  rw [min_eq_left early.le] at safe
  exact le_antisymm witness safe

end NJBoundary
