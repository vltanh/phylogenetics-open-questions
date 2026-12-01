import ScaleDesign.Main

namespace ScaleDesignChallenge
open ScaleDesign Set

theorem certificate_optimal {ι : Type*} [Fintype ι]
    {M : Sym2} (hM : PD M) (u v w : ι → ℝ) {C x y λ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i=C)
    (hc : Certificate M u v w x y λ) :
    ∀ w' : ι → ℝ, (∀ i, 0 ≤ w' i) → (∑ i, w' i=C) →
      value (info M u v w) ≤ value (info M u v w') := by
  exact ScaleDesign.certificate_optimal hM u v w hw hs hc

theorem optimum_certificate {ι : Type*} [Fintype ι]
    {M : Sym2} (hM : PD M) (u v w : ι → ℝ) {C : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hC : 0 < C) (hs : ∑ i, w i=C)
    (hopt : ∀ w' : ι → ℝ, (∀ i, 0 ≤ w' i) → (∑ i, w' i=C) →
      value (info M u v w) ≤ value (info M u v w')) :
    ∃ x y λ : ℝ, Certificate M u v w x y λ := by
  exact ScaleDesign.optimum_certificate hM u v w hw hC hs hopt

theorem certificate_lower_bound {ι : Type*} [Fintype ι]
    {M : Sym2} (hM : PD M) (u v w w' : ι → ℝ) {C x y λ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, 0 ≤ w' i) (hs' : ∑ i, w' i=C)
    (hsolve : solves (info M u v w) x y)
    (hub : ∀ i, score (u i) (v i) x y ≤ λ) :
    2*value (info M u v w)-quad M x y-C*λ ≤ value (info M u v w') := by
  exact ScaleDesign.certificate_lower_bound hM u v w w' hw hw' hs' hsolve hub

theorem line_compression {ι : Type*} [Fintype ι]
    (w a b : ι → ℝ) {C x y λ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hC : 0 < C) (hs : ∑ i, w i = C)
    (hxy : x ≠ 0 ∨ y ≠ 0) (hl : ∀ i, 0 < w i → x*a i+y*b i=λ) :
    ∃ i j : ι, ∃ α β : ℝ,
      0 < w i ∧ 0 < w j ∧ 0 ≤ α ∧ 0 ≤ β ∧ α+β=C ∧
      α*a i+β*a j=∑ k, w k*a k ∧ α*b i+β*b j=∑ k, w k*b k := by
  exact ScaleDesign.line_compression w a b hw hC hs hxy hl

theorem compress_certificate {ι : Type*} [Fintype ι]
    {M : Sym2} (hM : PD M) (u v w : ι → ℝ) {C x y λ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hC : 0 < C) (hs : ∑ i, w i=C)
    (hc : Certificate M u v w x y λ) :
    ∃ i j : ι, ∃ α β : ℝ,
      0 ≤ α ∧ 0 ≤ β ∧ α+β=C ∧
      value (pairInfo M (u i) (v i) (u j) (v j) α β)=value (info M u v w) := by
  exact ScaleDesign.compress_certificate hM u v w hw hC hs hc

theorem exists_two_scale_optimizer {ι : Type*} [Fintype ι] [Nonempty ι]
    {M : Sym2} (hM : PD M) (u v : ι → ℝ) {C : ℝ} (hC : 0 < C) :
    ∃ i j : ι, ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α+β=C ∧
      ∀ w : ι → ℝ, (∀ k, 0 ≤ w k) → (∑ k, w k=C) →
        value (pairInfo M (u i) (v i) (u j) (v j) α β) ≤ value (info M u v w) := by
  exact ScaleDesign.exists_two_scale_optimizer hM u v hC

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
  exact ScaleDesign.pair_polynomials M u₁ v₁ u₂ v₂ C t

theorem ratio_derivative_numerator (n₀ n₁ q₀ q₁ q₂ t : ℝ) :
    n₁*(q₀+q₁*t+q₂*t^2) - (n₀+n₁*t)*(q₁+2*q₂*t) =
      n₁*q₀-n₀*q₁-2*n₀*q₂*t-n₁*q₂*t^2 := by ring

theorem ratio_constant_of_coefficients (n₀ n₁ q₀ q₁ q₂ t : ℝ)
    (hq₀ : q₀ ≠ 0) (hden : q₀+q₁*t+q₂*t^2 ≠ 0)
    (hlinear : n₁*q₀=n₀*q₁) (hquadratic : n₀*q₂=0) :
    (n₀+n₁*t)/(q₀+q₁*t+q₂*t^2)=n₀/q₀ := by
  exact ScaleDesign.ratio_derivative_numerator n₀ n₁ q₀ q₁ q₂ t

theorem ratio_minimum_candidates (n₀ n₁ q₀ q₁ q₂ C t : ℝ)
    (ht : t ∈ Icc (0:ℝ) C)
    (hden : ∀ s ∈ Icc (0:ℝ) C, q₀+q₁*s+q₂*s^2 ≠ 0)
    (hmin : ∀ s ∈ Icc (0:ℝ) C,
      (n₀+n₁*t)/(q₀+q₁*t+q₂*t^2) ≤ (n₀+n₁*s)/(q₀+q₁*s+q₂*s^2)) :
    t=0 ∨ t=C ∨ n₁*q₀-n₀*q₁-2*n₀*q₂*t-n₁*q₂*t^2=0 := by
  exact ScaleDesign.ratio_minimum_candidates n₀ n₁ q₀ q₁ q₂ C t ht hden hmin

theorem ratio_constant_of_coefficients (n₀ n₁ q₀ q₁ q₂ t : ℝ)
    (hq₀ : q₀ ≠ 0) (hden : q₀+q₁*t+q₂*t^2 ≠ 0)
    (hlinear : n₁*q₀=n₀*q₁) (hquadratic : n₀*q₂=0) :
    (n₀+n₁*t)/(q₀+q₁*t+q₂*t^2)=n₀/q₀ := by
  exact ScaleDesign.ratio_constant_of_coefficients n₀ n₁ q₀ q₁ q₂ t hq₀ hden hlinear hquadratic

theorem dominance_variance {M N : Sym2} {θ : ℝ}
    (hM : PD M) (hN : PD N) (hθ : 0 < θ)
    (hdom : ∀ x y, θ*quad M x y ≤ quad N x y) :
    value N ≤ value M / θ := by
  exact ScaleDesign.dominance_variance hM hN hθ hdom

theorem two_cost_rounding {α β a b θ C : ℝ}
    (hC : α+β = C) (ha : 0 < a) (hb : 0 < b)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hθ : 0 ≤ θ)
    (hbudget : θ*C+a+b ≤ C) :
    a*(⌈θ*α/a⌉₊ : ℝ) + b*(⌈θ*β/b⌉₊ : ℝ) ≤ C ∧
    θ*α ≤ a*(⌈θ*α/a⌉₊ : ℝ) ∧ θ*β ≤ b*(⌈θ*β/b⌉₊ : ℝ) := by
  exact ScaleDesign.two_cost_rounding hC ha hb hα hβ hθ hbudget

theorem rounded_pair_variance {M : Sym2} (hM : PD M)
    (u₁ v₁ u₂ v₂ α β A B θ : ℝ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hαA : θ*α ≤ A) (hβB : θ*β ≤ B) :
    value (pairInfo M u₁ v₁ u₂ v₂ A B) ≤
      value (pairInfo M u₁ v₁ u₂ v₂ α β)/θ := by
  exact ScaleDesign.rounded_pair_variance hM u₁ v₁ u₂ v₂ α β A B θ hα hβ hA hB hθ hθ1 hαA hβB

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
  exact ScaleDesign.integer_pair_guarantee hM u₁ v₁ u₂ v₂ α β a b C hα hβ hab ha hb hroom

theorem hasDerivAt_value_affine {M : Sym2} (H : Sym2) (hdet : det M ≠ 0) :
    HasDerivAt (fun t : ℝ => value (affine M H t))
      (-quad H (zx M) (zy M)) 0 := by
  exact ScaleDesign.hasDerivAt_value_affine H hdet

theorem pd_of_entries {M : Sym2} (ha : 0 < M.a) (hd : 0 < det M) : PD M := by
  exact ScaleDesign.pd_of_entries ha hd

end ScaleDesignChallenge
