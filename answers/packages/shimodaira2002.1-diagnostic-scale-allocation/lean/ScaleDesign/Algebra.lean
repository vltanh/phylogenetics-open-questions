import ScaleDesign.Defs

namespace ScaleDesign

theorem pd_psd {M : Sym2} (h : PD M) : PSD M := by
  intro x y
  by_cases hx : x = 0
  · by_cases hy : y = 0
    · simp [quad, hx, hy]
    · exact le_of_lt (h x y (Or.inr hy))
  · exact le_of_lt (h x y (Or.inl hx))

theorem pd_det {M : Sym2} (h : PD M) : 0 < det M := by
  have ha : 0 < M.a := by simpa [quad] using h 1 0 (Or.inl one_ne_zero)
  have hh := h (-M.b) M.a (Or.inr (ne_of_gt ha))
  have he : quad M (-M.b) M.a = M.a * det M := by unfold quad det; ring
  rw [he] at hh
  exact pos_of_mul_pos_right hh (le_of_lt ha)

theorem pd_of_entries {M : Sym2} (ha : 0 < M.a) (hd : 0 < det M) : PD M := by
  intro x y hxy
  have he : M.a * quad M x y = (M.a*x+M.b*y)^2 + det M*y^2 := by
    unfold quad det; ring
  have hp : 0 < M.a * quad M x y := by
    rw [he]
    by_cases hy : y = 0
    · have hx : x ≠ 0 := hxy.resolve_right (not_not_intro hy)
      simpa [hy] using sq_pos_of_ne_zero (mul_ne_zero (ne_of_gt ha) hx)
    · have hs : 0 < y^2 := sq_pos_of_ne_zero hy
      nlinarith [sq_nonneg (M.a*x+M.b*y), mul_pos hd hs]
  exact pos_of_mul_pos_right hp (le_of_lt ha)

theorem quad_info {ι : Type*} [Fintype ι] (M : Sym2) (u v w : ι → ℝ) (x y : ℝ) :
    quad (info M u v w) x y = quad M x y + ∑ i, w i*score (u i) (v i) x y := by
  have he : (∑ i, w i*score (u i) (v i) x y) =
      (∑ i, w i*(u i)^2)*x^2 + 2*(∑ i, w i*u i*v i)*x*y +
        (∑ i, w i*(v i)^2)*y^2 := by
    calc
      _ = ∑ i, ((w i*(u i)^2)*x^2 + 2*(w i*u i*v i)*x*y +
          (w i*(v i)^2)*y^2) := by
        apply Finset.sum_congr rfl
        intro i hi
        unfold score
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  rw [he]
  unfold quad info
  ring

theorem info_pd {ι : Type*} [Fintype ι] {M : Sym2} (hM : PD M)
    (u v w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) : PD (info M u v w) := by
  intro x y hxy
  rw [quad_info]
  exact add_pos_of_pos_of_nonneg (hM x y hxy)
    (Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _)))

theorem quad_pair (M : Sym2) (u₁ v₁ u₂ v₂ α β x y : ℝ) :
    quad (pairInfo M u₁ v₁ u₂ v₂ α β) x y =
      quad M x y + α*score u₁ v₁ x y + β*score u₂ v₂ x y := by
  unfold quad pairInfo score; ring

theorem pair_pd {M : Sym2} (hM : PD M) (u₁ v₁ u₂ v₂ α β : ℝ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) : PD (pairInfo M u₁ v₁ u₂ v₂ α β) := by
  intro x y hxy
  rw [quad_pair]
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (hM x y hxy) (mul_nonneg hα (sq_nonneg _)))
    (mul_nonneg hβ (sq_nonneg _))

theorem canonical_solves {M : Sym2} (h : det M ≠ 0) : solves M (zx M) (zy M) := by
  constructor <;> unfold zx zy <;> field_simp [h] <;> unfold det at * <;> nlinarith

theorem value_of_solves {M : Sym2} {x y : ℝ} (h : det M ≠ 0)
    (hs : solves M x y) : value M = x-y := by
  rcases hs with ⟨hx, hy⟩
  apply (div_eq_iff h).2
  unfold det
  linear_combination -(M.d+M.b)*hx + (M.a+M.b)*hy

theorem variational_identity {M : Sym2} {x y s t : ℝ} (h : solves M x y) :
    (x-y) - (2*(s-t)-quad M s t) = quad M (x-s) (y-t) := by
  rcases h with ⟨hx, hy⟩
  unfold quad
  linear_combination (1:ℝ)*(2*s-x)*hx + (2*t-y)*hy

theorem variational_bound {M : Sym2} (hM : PD M) (s t : ℝ) :
    2*(s-t)-quad M s t ≤ value M := by
  have hn := ne_of_gt (pd_det hM)
  have hz := canonical_solves hn
  have he := variational_identity (s := s) (t := t) hz
  have hp := pd_psd hM (zx M-s) (zy M-t)
  rw [← value_of_solves hn hz] at he
  linarith

theorem same_action_value {M N : Sym2} {x y : ℝ}
    (hM : PD M) (hN : PD N) (hsM : solves M x y) (hsN : solves N x y) :
    value M = value N := by
  rw [value_of_solves (ne_of_gt (pd_det hM)) hsM,
      value_of_solves (ne_of_gt (pd_det hN)) hsN]

theorem dominance_variance {M N : Sym2} {θ : ℝ}
    (hM : PD M) (hN : PD N) (hθ : 0 < θ)
    (hdom : ∀ x y, θ*quad M x y ≤ quad N x y) :
    value N ≤ value M / θ := by
  let x := zx N
  let y := zy N
  have hz := canonical_solves (ne_of_gt (pd_det hN))
  have hv : value N = x-y := value_of_solves (ne_of_gt (pd_det hN)) hz
  have hq : quad N x y = x-y := by
    rcases hz with ⟨hx, hy⟩
    unfold quad
    dsimp [x, y] at *
    linear_combination x*hx + y*hy
  have hb := variational_bound hM (θ*x) (θ*y)
  have he : quad M (θ*x) (θ*y) = θ^2*quad M x y := by unfold quad; ring
  rw [he] at hb
  have hd := mul_le_mul_of_nonneg_left (hdom x y) (le_of_lt hθ)
  rw [hq] at hd
  apply (le_div_iff₀ hθ).2
  rw [hv]
  nlinarith

theorem pair_polynomials (M : Sym2) (u₁ v₁ u₂ v₂ C t : ℝ) :
    let P := pairInfo M u₁ v₁ u₂ v₂ 0 C
    let A := u₁^2-u₂^2
    let B := u₁*v₁-u₂*v₂
    let D := v₁^2-v₂^2
    let q₀ := det P
    let q₁ := A*P.d+P.a*D-2*P.b*B
    let q₂ := -(u₁*v₂-v₁*u₂)^2
    let n₀ := P.a+P.d+2*P.b
    let n₁ := A+D+2*B
    value (pairInfo M u₁ v₁ u₂ v₂ t (C-t)) =
      (n₀+n₁*t)/(q₀+q₁*t+q₂*t^2) := by
  dsimp [value, pairInfo, det]
  congr 1 <;> ring

theorem ratio_derivative_numerator (n₀ n₁ q₀ q₁ q₂ t : ℝ) :
    n₁*(q₀+q₁*t+q₂*t^2) - (n₀+n₁*t)*(q₁+2*q₂*t) =
      n₁*q₀-n₀*q₁-2*n₀*q₂*t-n₁*q₂*t^2 := by ring

theorem ratio_constant_of_coefficients (n₀ n₁ q₀ q₁ q₂ t : ℝ)
    (hq₀ : q₀ ≠ 0) (hden : q₀+q₁*t+q₂*t^2 ≠ 0)
    (hlinear : n₁*q₀=n₀*q₁) (hquadratic : n₀*q₂=0) :
    (n₀+n₁*t)/(q₀+q₁*t+q₂*t^2)=n₀/q₀ := by
  apply (div_eq_div_iff hden hq₀).2
  linear_combination t*hlinear-t^2*hquadratic

theorem two_cost_rounding {α β a b θ C : ℝ}
    (hC : α+β = C) (ha : 0 < a) (hb : 0 < b)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hθ : 0 ≤ θ)
    (hbudget : θ*C+a+b ≤ C) :
    a*(⌈θ*α/a⌉₊ : ℝ) + b*(⌈θ*β/b⌉₊ : ℝ) ≤ C ∧
    θ*α ≤ a*(⌈θ*α/a⌉₊ : ℝ) ∧ θ*β ≤ b*(⌈θ*β/b⌉₊ : ℝ) := by
  have ha0 : 0 ≤ θ*α/a := div_nonneg (mul_nonneg hθ hα) (le_of_lt ha)
  have hb0 : 0 ≤ θ*β/b := div_nonneg (mul_nonneg hθ hβ) (le_of_lt hb)
  have hla := Nat.le_ceil (θ*α/a)
  have hlb := Nat.le_ceil (θ*β/b)
  have hua := Nat.ceil_lt_add_one ha0
  have hub := Nat.ceil_lt_add_one hb0
  have hla' := (div_le_iff₀ ha).1 hla
  have hlb' := (div_le_iff₀ hb).1 hlb
  have hua' := mul_lt_mul_of_pos_left hua ha
  have hub' := mul_lt_mul_of_pos_left hub hb
  have hea : a*(θ*α/a)=θ*α := by field_simp [ne_of_gt ha] <;> ring
  have heb : b*(θ*β/b)=θ*β := by field_simp [ne_of_gt hb] <;> ring
  rw [mul_add, hea, mul_one] at hua'
  rw [mul_add, heb, mul_one] at hub'
  constructor
  · nlinarith
  · constructor <;> nlinarith

theorem rounded_pair_variance {M : Sym2} (hM : PD M)
    (u₁ v₁ u₂ v₂ α β A B θ : ℝ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hαA : θ*α ≤ A) (hβB : θ*β ≤ B) :
    value (pairInfo M u₁ v₁ u₂ v₂ A B) ≤
      value (pairInfo M u₁ v₁ u₂ v₂ α β)/θ := by
  apply dominance_variance (pair_pd hM _ _ _ _ _ _ hα hβ)
    (pair_pd hM _ _ _ _ _ _ hA hB) hθ
  intro x y
  rw [quad_pair,quad_pair]
  have h0 := mul_nonneg (sub_nonneg.mpr hθ1) (pd_psd hM x y)
  have h1 := mul_nonneg (sub_nonneg.mpr hαA) (sq_nonneg (u₁*x+v₁*y))
  have h2 := mul_nonneg (sub_nonneg.mpr hβB) (sq_nonneg (u₂*x+v₂*y))
  unfold score
  nlinarith

theorem integer_pair_guarantee {M : Sym2} (hM : PD M)
    (u₁ v₁ u₂ v₂ α β a b C : ℝ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hab : α+β=C)
    (ha : 0<a) (hb : 0<b) (hroom : a+b<C) :
    let θ := (C-a-b)/C
    let A := a*(⌈θ*α/a⌉₊ : ℝ)
    let B := b*(⌈θ*β/b⌉₊ : ℝ)
    A+B ≤ C ∧
      value (pairInfo M u₁ v₁ u₂ v₂ A B) ≤
        C/(C-a-b)*value (pairInfo M u₁ v₁ u₂ v₂ α β) := by
  let θ := (C-a-b)/C
  have hC : 0<C := by linarith
  have hnum : 0<C-a-b := by linarith
  have hθ : 0<θ := div_pos hnum hC
  have he : θ*C=C-a-b := by dsimp [θ]; field_simp [ne_of_gt hC]
  have hθ1 : θ≤1 := by nlinarith
  have hbudget : θ*C+a+b≤C := by linarith
  have hr := two_cost_rounding hab ha hb hα hβ (le_of_lt hθ) hbudget
  have hv := rounded_pair_variance hM u₁ v₁ u₂ v₂ α β
    (a*(⌈θ*α/a⌉₊ : ℝ)) (b*(⌈θ*β/b⌉₊ : ℝ)) θ
    hα hβ (by positivity) (by positivity) hθ hθ1 hr.2.1 hr.2.2
  have hfactor : value (pairInfo M u₁ v₁ u₂ v₂ α β)/θ =
      C/(C-a-b)*value (pairInfo M u₁ v₁ u₂ v₂ α β) := by
    dsimp [θ]
    field_simp [ne_of_gt hC,ne_of_gt hnum]
  exact ⟨hr.1,hfactor ▸ hv⟩

end ScaleDesign
