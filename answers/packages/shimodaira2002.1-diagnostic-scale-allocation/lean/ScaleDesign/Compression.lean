import ScaleDesign.Algebra

namespace ScaleDesign

theorem between_weights {C l h T : ℝ} (hC : 0 < C)
    (hlh : l ≤ h) (hlo : C*l ≤ T) (hhi : T ≤ C*h) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α+β=C ∧ α*l+β*h=T := by
  by_cases he : l=h
  · refine ⟨C, 0, le_of_lt hC, le_rfl, by ring, ?_⟩
    nlinarith
  · have hd : 0 < h-l := sub_pos.mpr (lt_of_le_of_ne hlh he)
    refine ⟨(C*h-T)/(h-l), (T-C*l)/(h-l),
      div_nonneg (by linarith) (le_of_lt hd),
      div_nonneg (by linarith) (le_of_lt hd), ?_, ?_⟩ <;>
      field_simp [ne_of_gt hd] <;> ring

theorem line_compression_y {ι : Type*} [Fintype ι]
    (w a b : ι → ℝ) {C x y rate : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hC : 0 < C) (hs : ∑ i, w i = C)
    (hy : y ≠ 0) (hl : ∀ i, 0 < w i → x*a i+y*b i=rate) :
    ∃ i j : ι, ∃ α β : ℝ,
      0 < w i ∧ 0 < w j ∧ 0 ≤ α ∧ 0 ≤ β ∧ α+β=C ∧
      α*a i+β*a j=∑ k, w k*a k ∧ α*b i+β*b j=∑ k, w k*b k := by
  classical
  let s : Finset ι := Finset.univ.filter (fun i => 0 < w i)
  have hsne : s.Nonempty := by
    by_contra hn
    have hz : ∀ i, w i=0 := by
      intro i
      have hn' : ¬0 < w i := by
        intro hi
        exact hn ⟨i, by simp [s, hi]⟩
      linarith [hw i]
    simp only [hz, Finset.sum_const_zero] at hs
    linarith
  obtain ⟨i, hi, himin⟩ := Finset.exists_min_image s a hsne
  obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image s a hsne
  have hiw : 0 < w i := (Finset.mem_filter.mp hi).2
  have hjw : 0 < w j := (Finset.mem_filter.mp hj).2
  have hmin : C*a i ≤ ∑ k, w k*a k := by
    rw [← hs, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k hk
    by_cases hkw : 0 < w k
    · exact mul_le_mul_of_nonneg_left (himin k (by simp [s, hkw])) (hw k)
    · have hz : w k=0 := by linarith [hw k]
      simp [hz]
  have hmax : (∑ k, w k*a k) ≤ C*a j := by
    rw [← hs, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k hk
    by_cases hkw : 0 < w k
    · exact mul_le_mul_of_nonneg_left (hjmax k (by simp [s, hkw])) (hw k)
    · have hz : w k=0 := by linarith [hw k]
      simp [hz]
  obtain ⟨α, β, hα, hβ, hab, hfirst⟩ :=
    between_weights hC (himin j hj) hmin hmax
  have hsumline : x*(∑ k, w k*a k)+y*(∑ k, w k*b k)=C*rate := by
    calc
      _ = ∑ k, w k*(x*a k+y*b k) := by
        simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
        congr 1 <;> apply Finset.sum_congr rfl <;> intro k hk <;> ring
      _ = ∑ k, w k*rate := by
        apply Finset.sum_congr rfl
        intro k hk
        by_cases hkpos : 0 < w k
        · rw [hl k hkpos]
        · have hz : w k=0 := by linarith [hw k]
          simp [hz]
      _ = C*rate := by rw [← Finset.sum_mul, hs]
  have hpairline : x*(α*a i+β*a j)+y*(α*b i+β*b j)=C*rate := by
    linear_combination α*(hl i hiw)+β*(hl j hjw)+rate*hab
  have hzero : y*((α*b i+β*b j)-(∑ k, w k*b k))=0 := by
    rw [hfirst] at hpairline
    nlinarith
  refine ⟨i,j,α,β,hiw,hjw,hα,hβ,hab,hfirst,?_⟩
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hy)

theorem line_compression {ι : Type*} [Fintype ι]
    (w a b : ι → ℝ) {C x y rate : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hC : 0 < C) (hs : ∑ i, w i = C)
    (hxy : x ≠ 0 ∨ y ≠ 0) (hl : ∀ i, 0 < w i → x*a i+y*b i=rate) :
    ∃ i j : ι, ∃ α β : ℝ,
      0 < w i ∧ 0 < w j ∧ 0 ≤ α ∧ 0 ≤ β ∧ α+β=C ∧
      α*a i+β*a j=∑ k, w k*a k ∧ α*b i+β*b j=∑ k, w k*b k := by
  by_cases hy : y ≠ 0
  · exact line_compression_y w a b hw hC hs hy hl
  · have hx : x ≠ 0 := hxy.resolve_right hy
    obtain ⟨i,j,α,β,hi,hj,ha,hb,hab,hb',ha'⟩ :=
      line_compression_y w b a hw hC hs hx
        (fun k hk => by simpa [add_comm] using hl k hk)
    exact ⟨i,j,α,β,hi,hj,ha,hb,hab,ha',hb'⟩

theorem certificate_optimal {ι : Type*} [Fintype ι]
    {M : Sym2} (hM : PD M) (u v w : ι → ℝ) {C x y rate : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i=C)
    (hc : Certificate M u v w x y rate) :
    ∀ w' : ι → ℝ, (∀ i, 0 ≤ w' i) → (∑ i, w' i=C) →
      value (info M u v w) ≤ value (info M u v w') := by
  intro w' hw' hs'
  rcases hc with ⟨hsolve, hub, hactive⟩
  have heq : (∑ i, w i*score (u i) (v i) x y)=C*rate := by
    calc
      _ = ∑ i, w i*rate := by
        apply Finset.sum_congr rfl
        intro i hi
        by_cases hp : 0 < w i
        · rw [hactive i hp]
        · have hz : w i=0 := by linarith [hw i]
          simp [hz]
      _ = C*rate := by rw [← Finset.sum_mul, hs]
  have hle : (∑ i, w' i*score (u i) (v i) x y) ≤ C*rate := by
    calc
      _ ≤ ∑ i, w' i*rate := Finset.sum_le_sum
        (fun i _ => mul_le_mul_of_nonneg_left (hub i) (hw' i))
      _ = C*rate := by rw [← Finset.sum_mul, hs']
  have hq : quad (info M u v w) x y=x-y := by
    rcases hsolve with ⟨h1,h2⟩
    unfold quad
    linear_combination x*h1+y*h2
  have hv := value_of_solves (ne_of_gt (pd_det (info_pd hM u v w hw))) hsolve
  have hb := variational_bound (info_pd hM u v w' hw') x y
  rw [quad_info] at hb hq
  rw [heq] at hq
  rw [hv]
  linarith

theorem certificate_lower_bound {ι : Type*} [Fintype ι]
    {M : Sym2} (hM : PD M) (u v w w' : ι → ℝ) {C x y rate : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, 0 ≤ w' i) (hs' : ∑ i, w' i=C)
    (hsolve : solves (info M u v w) x y)
    (hub : ∀ i, score (u i) (v i) x y ≤ rate) :
    2*value (info M u v w)-quad M x y-C*rate ≤ value (info M u v w') := by
  have hle : (∑ i, w' i*score (u i) (v i) x y) ≤ C*rate := by
    calc
      _ ≤ ∑ i, w' i*rate := Finset.sum_le_sum
        (fun i _ => mul_le_mul_of_nonneg_left (hub i) (hw' i))
      _ = C*rate := by rw [← Finset.sum_mul,hs']
  have hb := variational_bound (info_pd hM u v w' hw') x y
  have hv := value_of_solves (ne_of_gt (pd_det (info_pd hM u v w hw))) hsolve
  rw [quad_info] at hb
  rw [hv]
  linarith

theorem compress_certificate {ι : Type*} [Fintype ι]
    {M : Sym2} (hM : PD M) (u v w : ι → ℝ) {C x y rate : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hC : 0 < C) (hs : ∑ i, w i=C)
    (hc : Certificate M u v w x y rate) :
    ∃ i j : ι, ∃ α β : ℝ,
      0 ≤ α ∧ 0 ≤ β ∧ α+β=C ∧
      value (pairInfo M (u i) (v i) (u j) (v j) α β)=value (info M u v w) := by
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra hn
    push_neg at hn
    have h := hc.1.1
    simp [hn.1,hn.2] at h
  let a := fun i => u i*(u i*x+v i*y)
  let b := fun i => v i*(u i*x+v i*y)
  have hl : ∀ i, 0 < w i → x*a i+y*b i=rate := by
    intro i hi
    have hh := hc.2.2 i hi
    dsimp [a,b]
    unfold score at hh
    nlinarith [hh]
  obtain ⟨i,j,α,β,hi,hj,hα,hβ,hab,ha,hb⟩ := line_compression w a b hw hC hs hxy hl
  have hsolve : solves (pairInfo M (u i) (v i) (u j) (v j) α β) x y := by
    rcases hc.1 with ⟨h1,h2⟩
    have hsum1 : (∑ k, w k*a k)=
        (∑ k, w k*(u k)^2)*x+(∑ k, w k*u k*v k)*y := by
      dsimp [a]
      simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    have hsum2 : (∑ k, w k*b k)=
        (∑ k, w k*u k*v k)*x+(∑ k, w k*(v k)^2)*y := by
      dsimp [b]
      simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    rw [hsum1] at ha
    rw [hsum2] at hb
    dsimp [a,b] at ha hb
    dsimp [info] at h1 h2
    constructor <;> dsimp [pairInfo] <;> nlinarith [h1,h2,ha,hb]
  exact ⟨i,j,α,β,hα,hβ,hab,
    same_action_value (pair_pd hM _ _ _ _ _ _ hα hβ)
      (info_pd hM u v w hw) hsolve hc.1⟩

end ScaleDesign
