import PurvisConsensus.Main

namespace PurvisConsensus

theorem weighted_target (a b c : ℝ) : weightedScore a b c target = 6*a+5*b+6*c := by
  have hc := concrete_costs.1
  simp only [Prod.mk.inj_iff] at hc
  rcases hc with ⟨ha,hb,hc⟩
  simp only [weightedScore,ha,hb,hc]
  norm_num
  ring

/-- Exact rational conic decomposition, multiplied through by its positive denominator. -/
theorem certificate_identity (H : Family) (q : ConeCert) (h : GoodCert H q)
    (a b c : ℝ) :
    (q.denom : ℝ) * (weightedScore a b c H - weightedScore a b c target) =
      q.k₀ * f₀ a b c + q.k₁ * f₁ a b c + q.k₂ * f₂ a b c +
      q.k₃ * f₃ a b c + q.e₀ * a + q.e₁ * b + q.e₂ * c := by
  rcases h with ⟨_,hx,hy,hz,_⟩
  have ex : (q.denom : ℝ) * ((costA H : ℝ)-6) =
      -2*q.k₀+q.k₂+2*q.k₃+q.e₀ := by exact_mod_cast hx
  have ey : (q.denom : ℝ) * ((costB H : ℝ)-5) =
      3*q.k₀+3*q.k₁+q.k₂-q.k₃+q.e₁ := by exact_mod_cast hy
  have ez : (q.denom : ℝ) * ((costC H : ℝ)-6) =
      -2*q.k₁-q.k₂+2*q.k₃+q.e₂ := by exact_mod_cast hz
  calc
    (q.denom : ℝ) * (weightedScore a b c H - weightedScore a b c target) =
        a*((q.denom : ℝ)*((costA H : ℝ)-6)) +
        b*((q.denom : ℝ)*((costB H : ℝ)-5)) +
        c*((q.denom : ℝ)*((costC H : ℝ)-6)) := by
      rw [weighted_target]
      unfold weightedScore
      ring
    _ = _ := by
      rw [ex,ey,ez]
      unfold f₀ f₁ f₂ f₃
      ring

private theorem positive_seven (u v w x y z r A B C D E F G : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hr : 0 ≤ r)
    (hs : 0 < u+v+w+x+y+z+r)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (hE : 0 < E) (hF : 0 < F) (hG : 0 < G) :
    0 < u*A+v*B+w*C+x*D+y*E+z*F+r*G := by
  have nA := mul_nonneg hu (le_of_lt hA)
  have nB := mul_nonneg hv (le_of_lt hB)
  have nC := mul_nonneg hw (le_of_lt hC)
  have nD := mul_nonneg hx (le_of_lt hD)
  have nE := mul_nonneg hy (le_of_lt hE)
  have nF := mul_nonneg hz (le_of_lt hF)
  have nG := mul_nonneg hr (le_of_lt hG)
  by_cases pu : 0 < u
  · have p := mul_pos pu hA
    linarith
  by_cases pv : 0 < v
  · have p := mul_pos pv hB
    linarith
  by_cases pw : 0 < w
  · have p := mul_pos pw hC
    linarith
  by_cases px : 0 < x
  · have p := mul_pos px hD
    linarith
  by_cases py : 0 < y
  · have p := mul_pos py hE
    linarith
  by_cases pz : 0 < z
  · have p := mul_pos pz hF
    linarith
  have pr : 0 < r := by linarith
  have p := mul_pos pr hG
  linarith

theorem weighted_sufficient (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hf : InCone a b c) : IsMinimizer a b c := by
  intro t ht
  let q := certificate (costA (clusters t)) (costB (clusters t)) (costC (clusters t))
  have cert : GoodCert (clusters t) q := table_certificates _ (candidate_covered t ht)
  have den : 0 < (q.denom : ℝ) := by exact_mod_cast cert.1
  have eid := certificate_identity (clusters t) q cert a b c
  rcases hf with ⟨h0,h1,h2,h3⟩
  have n0 := mul_nonneg (show 0 ≤ (q.k₀ : ℝ) by positivity) h0
  have n1 := mul_nonneg (show 0 ≤ (q.k₁ : ℝ) by positivity) h1
  have n2 := mul_nonneg (show 0 ≤ (q.k₂ : ℝ) by positivity) h2
  have n3 := mul_nonneg (show 0 ≤ (q.k₃ : ℝ) by positivity) h3
  have ne0 := mul_nonneg (show 0 ≤ (q.e₀ : ℝ) by positivity) ha
  have ne1 := mul_nonneg (show 0 ≤ (q.e₁ : ℝ) by positivity) hb
  have ne2 := mul_nonneg (show 0 ≤ (q.e₂ : ℝ) by positivity) hc
  nlinarith

theorem weighted_strict_sufficient (a b c : ℝ) (ha : 0 < a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hf : InsideCone a b c) : IsUniqueMinimizer a b c := by
  intro t ht hne
  let q := certificate (costA (clusters t)) (costB (clusters t)) (costC (clusters t))
  have cert : GoodCert (clusters t) q := table_certificates _ (candidate_covered t ht)
  have den : 0 < (q.denom : ℝ) := by exact_mod_cast cert.1
  have hs : 0 < (q.k₀ : ℝ)+q.k₁+q.k₂+q.k₃+q.e₀ := by
    exact_mod_cast cert.2.2.2.2 hne
  have eid := certificate_identity (clusters t) q cert a b c
  rcases hf with ⟨h0,h1,h2,h3⟩
  have pos : 0 < (q.k₀ : ℝ)*f₀ a b c+q.k₁*f₁ a b c+
      q.k₂*f₂ a b c+q.k₃*f₃ a b c+q.e₀*a := by
    simpa using positive_seven q.k₀ q.k₁ q.k₂ q.k₃ q.e₀ 0 0
      (f₀ a b c) (f₁ a b c) (f₂ a b c) (f₃ a b c) a 1 1
      (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) (by norm_num) (by norm_num) (by simpa using hs)
      h0 h1 h2 h3 ha (by norm_num) (by norm_num)
  have ne1 := mul_nonneg (show 0 ≤ (q.e₁ : ℝ) by positivity) hb
  have ne2 := mul_nonneg (show 0 ≤ (q.e₂ : ℝ) by positivity) hc
  nlinarith

theorem competitor_differences (a b c : ℝ) :
    weightedScore a b c (clusters inputA)-weightedScore a b c target = f₀ a b c ∧
    weightedScore a b c (clusters inputC)-weightedScore a b c target = f₁ a b c ∧
    weightedScore a b c (clusters rival)-weightedScore a b c target = f₂ a b c ∧
    weightedScore a b c (clusters inputB)-weightedScore a b c target = f₃ a b c := by
  have hs := concrete_costs
  simp only [Prod.mk.inj_iff] at hs
  rcases hs with ⟨⟨h1,h2,h3⟩,⟨h4,h5,h6⟩,⟨h7,h8,h9⟩,
    ⟨h10,h11,h12⟩,⟨h13,h14,h15⟩⟩
  simp only [weightedScore,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15]
  norm_num [f₀,f₁,f₂,f₃]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem weighted_necessary (a b c : ℝ) (h : IsMinimizer a b c) : InCone a b c := by
  have hA := h inputA concrete_candidates.1
  have hB := h inputB concrete_candidates.2.1
  have hC := h inputC concrete_candidates.2.2.1
  have hD := h rival concrete_candidates.2.2.2.2
  rcases competitor_differences a b c with ⟨e0,e1,e2,e3⟩
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem weighted_strict_necessary (a b c : ℝ) (h : IsUniqueMinimizer a b c) :
    InsideCone a b c := by
  have hA := h inputA concrete_candidates.1 competitors_distinct.1
  have hB := h inputB concrete_candidates.2.1 competitors_distinct.2.1
  have hC := h inputC concrete_candidates.2.2.1 competitors_distinct.2.2.1
  have hD := h rival concrete_candidates.2.2.2.2 competitors_distinct.2.2.2
  rcases competitor_differences a b c with ⟨e0,e1,e2,e3⟩
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

/-- An exact cone on the full nonnegative orthant, including zero-weight profiles. -/
theorem exact_weight_cone (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    IsMinimizer a b c ↔ InCone a b c :=
  ⟨weighted_necessary a b c,weighted_sufficient a b c ha hb hc⟩

theorem extra_rival_difference (a b c : ℝ) :
    weightedScore a b c (clusters extraRival)-weightedScore a b c target = 2*a := by
  have hc := extra_rival_data.2.2
  simp only [Prod.mk.inj_iff] at hc
  rcases hc with ⟨h1,h2,h3⟩
  rw [weighted_target]
  simp only [weightedScore,h1,h2,h3]
  norm_num
  ring

/-- The full nonnegative orthant, with the exact coordinate-boundary condition. -/
theorem exact_unique_weight_cone_nonnegative (a b c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    IsUniqueMinimizer a b c ↔ 0 < a ∧ InsideCone a b c := by
  constructor
  · intro h
    have he := h extraRival extra_rival_data.1 extra_rival_data.2.1
    have ed := extra_rival_difference a b c
    exact ⟨by linarith,weighted_strict_necessary a b c h⟩
  · rintro ⟨pa,hf⟩
    exact weighted_strict_sufficient a b c pa hb hc hf

/-- On positive profiles only the four competitor facets remain. -/
theorem exact_unique_weight_cone (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IsUniqueMinimizer a b c ↔ InsideCone a b c :=
  ⟨weighted_strict_necessary a b c,
    weighted_strict_sufficient a b c ha (le_of_lt hb) (le_of_lt hc)⟩

/-- The central input can have any weight in an exact open interval of ratio six. -/
theorem central_weight_interval (b : ℝ) (hb : 0 < b) :
    IsUniqueMinimizer 1 b 1 ↔ (2/3 : ℝ) < b ∧ b < 4 := by
  rw [exact_unique_weight_cone 1 b 1 (by norm_num) hb (by norm_num)]
  unfold InsideCone f₀ f₁ f₂ f₃
  constructor
  · rintro ⟨h0,h1,h2,h3⟩
    constructor <;> linarith
  · rintro ⟨h0,h1⟩
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

end PurvisConsensus
