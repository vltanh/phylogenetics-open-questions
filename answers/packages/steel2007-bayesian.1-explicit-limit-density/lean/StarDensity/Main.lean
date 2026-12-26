import StarDensity.Defs

/-! Scalar inversion and Jacobian identities for the normalized three-kernel map. -/
namespace StarDensity
noncomputable section

theorem scalarSum_strictMono (g : ℝ ≃o ℝ) (a b c : ℝ) :
    StrictMono (scalarSum g a b c) := by
  intro x y hxy
  have h₁ := g.symm.strictMono (add_lt_add_left hxy a)
  have h₂ := g.symm.strictMono (add_lt_add_left hxy b)
  have h₃ := g.symm.strictMono (add_lt_add_left hxy c)
  exact add_lt_add (add_lt_add h₁ h₂) h₃

theorem scalarSum_continuous (g : ℝ ≃o ℝ) (a b c : ℝ) :
    Continuous (scalarSum g a b c) := by
  exact ((g.symm.continuous.comp (continuous_id.add continuous_const)).add
    (g.symm.continuous.comp (continuous_id.add continuous_const))).add
    (g.symm.continuous.comp (continuous_id.add continuous_const))

theorem scalarSum_lower (g : ℝ ≃o ℝ) (a b c : ℝ) :
    scalarSum g a b c (lower g a b c) ≤ 0 := by
  have ha : a ≤ max a (max b c) := le_max_left _ _
  have hb : b ≤ max a (max b c) := (le_max_left b c).trans (le_max_right _ _)
  have hc : c ≤ max a (max b c) := (le_max_right b c).trans (le_max_right _ _)
  have h₁ : g.symm (lower g a b c + a) ≤ 0 := by
    have h := g.symm.monotone (show lower g a b c + a ≤ g 0 by dsimp [lower]; linarith)
    simpa using h
  have h₂ : g.symm (lower g a b c + b) ≤ 0 := by
    have h := g.symm.monotone (show lower g a b c + b ≤ g 0 by dsimp [lower]; linarith)
    simpa using h
  have h₃ : g.symm (lower g a b c + c) ≤ 0 := by
    have h := g.symm.monotone (show lower g a b c + c ≤ g 0 by dsimp [lower]; linarith)
    simpa using h
  dsimp [scalarSum]
  linarith

theorem scalarSum_upper (g : ℝ ≃o ℝ) (a b c : ℝ) :
    0 ≤ scalarSum g a b c (upper g a b c) := by
  have ha : min a (min b c) ≤ a := min_le_left _ _
  have hb : min a (min b c) ≤ b := (min_le_right _ _).trans (min_le_left b c)
  have hc : min a (min b c) ≤ c := (min_le_right _ _).trans (min_le_right b c)
  have h₁ : 0 ≤ g.symm (upper g a b c + a) := by
    have h := g.symm.monotone (show g 0 ≤ upper g a b c + a by dsimp [upper]; linarith)
    simpa using h
  have h₂ : 0 ≤ g.symm (upper g a b c + b) := by
    have h := g.symm.monotone (show g 0 ≤ upper g a b c + b by dsimp [upper]; linarith)
    simpa using h
  have h₃ : 0 ≤ g.symm (upper g a b c + c) := by
    have h := g.symm.monotone (show g 0 ≤ upper g a b c + c by dsimp [upper]; linarith)
    simpa using h
  dsimp [scalarSum]
  linarith

theorem scalar_root_existsUnique (g : ℝ ≃o ℝ) (a b c : ℝ) :
    ∃! t : ℝ, scalarSum g a b c t = 0 := by
  obtain ⟨t, ht⟩ := intermediate_value_univ₂ (scalarSum_continuous g a b c)
    (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
    (scalarSum_lower g a b c) (scalarSum_upper g a b c)
  refine ⟨t, ht, ?_⟩
  intro s hs
  exact (scalarSum_strictMono g a b c).injective (hs.trans ht.symm)

theorem scalar_root_bracket (g : ℝ ≃o ℝ) (a b c t : ℝ)
    (ht : scalarSum g a b c t = 0) :
    lower g a b c ≤ t ∧ t ≤ upper g a b c := by
  constructor
  · by_contra! h
    have hmono := scalarSum_strictMono g a b c h
    have hlo := scalarSum_lower g a b c
    linarith
  · by_contra! h
    have hmono := scalarSum_strictMono g a b c h
    have hhi := scalarSum_upper g a b c
    linarith

theorem decoded_mass (g : ℝ ≃o ℝ) (p w t : ℝ) (hp : 0 < p) (hw : 0 < w) :
    w * Real.exp (g (g.symm (t + Real.log p - Real.log w))) = Real.exp t * p := by
  rw [g.apply_symm_apply, Real.exp_sub, Real.exp_add, Real.exp_log hp, Real.exp_log hw]
  field_simp [ne_of_gt hw]

theorem decoded_normalization (g : ℝ ≃o ℝ) (p q r u v w t : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hs : p+q+r=1) :
    let A := u * Real.exp (g (g.symm (t + Real.log p - Real.log u)))
    let B := v * Real.exp (g (g.symm (t + Real.log q - Real.log v)))
    let C := w * Real.exp (g (g.symm (t + Real.log r - Real.log w)))
    A/(A+B+C)=p ∧ B/(A+B+C)=q ∧ C/(A+B+C)=r := by
  dsimp
  rw [decoded_mass g p u t hp hu, decoded_mass g q v t hq hv,
    decoded_mass g r w t hr hw]
  have he : Real.exp t ≠ 0 := ne_of_gt (Real.exp_pos t)
  have hsum : Real.exp t*p+Real.exp t*q+Real.exp t*r=Real.exp t := by
    calc
      _ = Real.exp t * (p+q+r) := by ring
      _ = Real.exp t := by rw [hs]; ring
  rw [hsum]
  constructor
  · field_simp
  constructor <;> field_simp

theorem decoded_plane (g : ℝ ≃o ℝ) (a b c t : ℝ)
    (ht : scalarSum g a b c t = 0) :
    g.symm (t+c) = -g.symm (t+a)-g.symm (t+b) := by
  dsimp [scalarSum] at ht
  linarith

theorem equal_logodds_plane_unique (g : ℝ ≃o ℝ) (x₁ x₂ x₃ y₁ y₂ y₃ : ℝ)
    (hx : x₁+x₂+x₃=0) (hy : y₁+y₂+y₃=0)
    (h₁ : g x₁-g x₃=g y₁-g y₃) (h₂ : g x₂-g x₃=g y₂-g y₃) :
    x₁=y₁ ∧ x₂=y₂ ∧ x₃=y₃ := by
  have hshift₁ : g x₁-g y₁=g x₃-g y₃ := by linarith
  have hshift₂ : g x₂-g y₂=g x₃-g y₃ := by linarith
  have h₃ : g x₃=g y₃ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have hx₃ : x₃<y₃ := (g.strictMono.lt_iff_lt).mp h
      have hx₁ : x₁<y₁ := (g.strictMono.lt_iff_lt).mp (by linarith)
      have hx₂ : x₂<y₂ := (g.strictMono.lt_iff_lt).mp (by linarith)
      linarith
    · have hx₃ : y₃<x₃ := (g.strictMono.lt_iff_lt).mp h
      have hx₁ : y₁<x₁ := (g.strictMono.lt_iff_lt).mp (by linarith)
      have hx₂ : y₂<x₂ := (g.strictMono.lt_iff_lt).mp (by linarith)
      linarith
  exact ⟨g.injective (by linarith), g.injective (by linarith), g.injective h₃⟩

theorem prob1_partial_x (f₁ f₂ f₃ : ℝ → ℝ) (x y a c : ℝ)
    (h₁ : HasDerivAt f₁ (f₁ x*a) x)
    (h₃ : HasDerivAt f₃ (f₃ (-x-y)*c) (-x-y))
    (hs : f₁ x+f₂ y+f₃ (-x-y) ≠ 0) :
    HasDerivAt (fun t => prob1 f₁ f₂ f₃ t y)
      (j11 (f₁ x) (f₂ y) (f₃ (-x-y)) a c) x := by
  have hn : HasDerivAt (fun t : ℝ => -t-y) (-1) x := by
    simpa using (hasDerivAt_id' x).neg.sub_const y
  have hc : HasDerivAt (fun t => f₃ (-t-y)) (-(f₃ (-x-y)*c)) x := by
    simpa only [Function.comp_def, mul_neg_one] using h₃.comp x hn
  have hd := (h₁.fun_add (hasDerivAt_const x (f₂ y))).fun_add hc
  simpa only [prob1, j11, add_zero, sub_eq_add_neg] using h₁.fun_div hd hs

theorem prob1_partial_y (f₁ f₂ f₃ : ℝ → ℝ) (x y b c : ℝ)
    (h₂ : HasDerivAt f₂ (f₂ y*b) y)
    (h₃ : HasDerivAt f₃ (f₃ (-x-y)*c) (-x-y))
    (hs : f₁ x+f₂ y+f₃ (-x-y) ≠ 0) :
    HasDerivAt (fun t => prob1 f₁ f₂ f₃ x t)
      (j12 (f₁ x) (f₂ y) (f₃ (-x-y)) b c) y := by
  have hn : HasDerivAt (fun t : ℝ => -x-t) (-1) y := by
    simpa using (hasDerivAt_id' y).const_sub (-x)
  have hc : HasDerivAt (fun t => f₃ (-x-t)) (-(f₃ (-x-y)*c)) y := by
    simpa only [Function.comp_def, mul_neg_one] using h₃.comp y hn
  have hd := ((hasDerivAt_const y (f₁ x)).fun_add h₂).fun_add hc
  simpa only [prob1, j12, zero_add, zero_mul, sub_eq_add_neg, neg_mul] using
    (hasDerivAt_const y (f₁ x)).fun_div hd hs

theorem prob2_partial_x (f₁ f₂ f₃ : ℝ → ℝ) (x y a c : ℝ)
    (h₁ : HasDerivAt f₁ (f₁ x*a) x)
    (h₃ : HasDerivAt f₃ (f₃ (-x-y)*c) (-x-y))
    (hs : f₁ x+f₂ y+f₃ (-x-y) ≠ 0) :
    HasDerivAt (fun t => prob2 f₁ f₂ f₃ t y)
      (j21 (f₁ x) (f₂ y) (f₃ (-x-y)) a c) x := by
  have hn : HasDerivAt (fun t : ℝ => -t-y) (-1) x := by
    simpa using (hasDerivAt_id' x).neg.sub_const y
  have hc : HasDerivAt (fun t => f₃ (-t-y)) (-(f₃ (-x-y)*c)) x := by
    simpa only [Function.comp_def, mul_neg_one] using h₃.comp x hn
  have hd := (h₁.fun_add (hasDerivAt_const x (f₂ y))).fun_add hc
  simpa only [prob2, j21, add_zero, zero_add, zero_mul, sub_eq_add_neg, neg_mul] using
    (hasDerivAt_const x (f₂ y)).fun_div hd hs

theorem prob2_partial_y (f₁ f₂ f₃ : ℝ → ℝ) (x y b c : ℝ)
    (h₂ : HasDerivAt f₂ (f₂ y*b) y)
    (h₃ : HasDerivAt f₃ (f₃ (-x-y)*c) (-x-y))
    (hs : f₁ x+f₂ y+f₃ (-x-y) ≠ 0) :
    HasDerivAt (fun t => prob2 f₁ f₂ f₃ x t)
      (j22 (f₁ x) (f₂ y) (f₃ (-x-y)) b c) y := by
  have hn : HasDerivAt (fun t : ℝ => -x-t) (-1) y := by
    simpa using (hasDerivAt_id' y).const_sub (-x)
  have hc : HasDerivAt (fun t => f₃ (-x-t)) (-(f₃ (-x-y)*c)) y := by
    simpa only [Function.comp_def, mul_neg_one] using h₃.comp y hn
  have hd := ((hasDerivAt_const y (f₁ x)).fun_add h₂).fun_add hc
  simpa only [prob2, j22, zero_add, sub_eq_add_neg] using h₂.fun_div hd hs

theorem jacobian_identity (A B C a b c : ℝ) (hs : A+B+C ≠ 0) :
    jacobian A B C a b c = A*B*C*(a*b+a*c+b*c)/(A+B+C)^3 := by
  dsimp [jacobian,j11,j12,j21,j22]
  field_simp [hs]
  <;> ring

theorem jacobian_simplex (A B C a b c : ℝ) (hs : A+B+C ≠ 0) :
    jacobian A B C a b c =
      (A/(A+B+C))*(B/(A+B+C))*(C/(A+B+C))*(a*b+a*c+b*c) := by
  rw [jacobian_identity A B C a b c hs]
  field_simp [hs]
  <;> ring

theorem logOddsDet_identity (a b c : ℝ) :
    logOddsDet a b c = a*b+a*c+b*c := by
  dsimp [logOddsDet]
  ring

theorem jacobian_positive (A B C a b c : ℝ)
    (hA : 0<A) (hB : 0<B) (hC : 0<C)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    0 < jacobian A B C a b c := by
  have hs : 0 < A+B+C := by positivity
  rw [jacobian_identity A B C a b c (ne_of_gt hs)]
  positivity

theorem inverse_matrix_identity (a b c : ℝ) (hd : a*b+a*c+b*c ≠ 0) :
    ((a+c)*((b+c)/(a*b+a*c+b*c)) + c*(-c/(a*b+a*c+b*c))=1) ∧
    ((a+c)*(-c/(a*b+a*c+b*c)) + c*((a+c)/(a*b+a*c+b*c))=0) := by
  constructor <;> rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  · convert div_self hd using 1 <;> ring
  · rw [show (a+c)*(-c)+c*(a+c) = 0 by ring, zero_div]

theorem density_positive (p q r a b c gaussian : ℝ)
    (hp : 0<p) (hq : 0<q) (hr : 0<r)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hg : 0<gaussian) :
    0 < densityExpression p q r a b c gaussian := by
  dsimp [densityExpression]
  positivity

theorem gaussian_plane_identity (x y : ℝ) :
    x^2+y^2+(-x-y)^2 = 2*(x^2+x*y+y^2) := by ring

theorem center_jacobian (A m : ℝ) (hA : A ≠ 0) :
    jacobian A A A m m m = m^2/9 := by
  have hs : A+A+A ≠ 0 := by intro h; apply hA; linarith
  rw [jacobian_identity A A A m m m hs]
  field_simp [hA, hs]
  <;> ring

end
end StarDensity
