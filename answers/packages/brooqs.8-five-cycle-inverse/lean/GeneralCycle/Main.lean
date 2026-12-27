import GeneralCycle.Defs

open scoped BigOperators
namespace GeneralCycle

theorem middle_pair_inverse (u v : ℝ) (hu : 0 < u) (hu1 : u < 1)
    (hv : 0 < v) (hv1 : v < 1) :
    middleThird (crossLeft u v) (crossRight u v) = u ∧
    middleFourth (crossLeft u v) (crossRight u v) = v := by
  have ha : 1-u ≠ 0 := by linarith
  have hb : 1-v ≠ 0 := by linarith
  have hp : 0 < crossLeft u v := by unfold crossLeft; positivity
  have hq : 0 < crossRight u v := by unfold crossRight; positivity
  have h1 : 1+crossLeft u v ≠ 0 := by positivity
  have h2 : 1+crossRight u v ≠ 0 := by positivity
  constructor <;> simp only [middleThird, middleFourth, crossLeft, crossRight] <;>
    field_simp [ha,hb,h1,h2] <;> ring

theorem middle_pair_unique (u v a b : ℝ)
    (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hv1 : v < 1)
    (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1)
    (hp : crossLeft u v = crossLeft a b)
    (hq : crossRight u v = crossRight a b) :
    u=a ∧ v=b := by
  have h1 := middle_pair_inverse u v hu hu1 hv hv1
  have h2 := middle_pair_inverse a b ha ha1 hb hb1
  rw [hp,hq] at h1
  exact ⟨h1.1.symm.trans h2.1,h1.2.symm.trans h2.2⟩

theorem seven_scalar_positive (u : ℝ) (hu : 0 < u) (hu1 : u < 1) :
    0 < sevenScalar u := by
  unfold sevenScalar
  have hnum : 0 < (1-u)^2 := sq_pos_of_pos (by linarith)
  exact div_pos hnum hu

theorem seven_scalar_quadratic (u : ℝ) (hu : u ≠ 0) :
    sevenPolynomial (sevenScalar u) u = 0 := by
  unfold sevenPolynomial sevenScalar
  field_simp [hu]
  ring

theorem seven_scalar_unique (u v : ℝ) (hu : 0 < u) (hu1 : u < 1)
    (hv : 0 < v) (hv1 : v < 1)
    (h : sevenScalar u = sevenScalar v) : u=v := by
  have hprod : u*v < 1 := calc
    u*v < 1*v := mul_lt_mul_of_pos_right hu1 hv
    _ = v := one_mul _
    _ < 1 := hv1
  have hn : 1-u*v ≠ 0 := ne_of_gt (by linarith)
  have hEq : v*(1-u)^2 = u*(1-v)^2 := by
    unfold sevenScalar at h
    simpa only [mul_comm] using (div_eq_div_iff hu.ne' hv.ne').mp h
  have hf : (v-u)*(1-u*v) = 0 := by nlinarith [hEq]
  have hzero : v-u=0 := (mul_eq_zero.mp hf).resolve_right hn
  linarith

theorem mixture_contrast (g i j d P xi xj : ℝ) :
    generalDelta g i j d P xi xj =
      g * (i*(d-j-2)*P*(1-xi)*(1-xj)/3) +
      (1-g) * ((i-1)*(d-j-1)*P*(1-xi)*(1-xj)/3) := by
  unfold generalDelta mixWeight
  ring

theorem one_gap_nonnegative (t u : ℝ) (ht : t ≤ 1) (hu : u ≤ 1) :
    0 ≤ gap t u := by
  unfold gap
  linarith

theorem one_gap_positive (t u : ℝ) (ht : t < 1) (hu : u ≤ 1) :
    0 < gap t u := by
  unfold gap
  linarith

theorem coefficient_sum_positive {α : Type*} (s : Finset α) (t u : α → ℝ)
    (ht : ∀ i ∈ s, t i ≤ 1) (hu : ∀ i ∈ s, u i ≤ 1)
    (hstrict : ∃ i ∈ s, t i < 1) :
    0 < ∑ i ∈ s, gap (t i) (u i) := by
  have hn : ∀ i ∈ s, 0 ≤ gap (t i) (u i) := by
    intro i hi
    exact one_gap_nonnegative (t i) (u i) (ht i hi) (hu i hi)
  rcases hstrict with ⟨i,hi,hlt⟩
  exact Finset.sum_pos' hn ⟨i,hi,one_gap_positive (t i) (u i) hlt (hu i hi)⟩

theorem inheritance_recovery (g xLeft xRight N SL SR SE : ℝ)
    (hc : coefficient N SL SR ≠ 0) :
    recoverG (f01 g xLeft xRight N SL SR SE) N SL SR SE
      (g*(1-xLeft)) ((1-g)*(1-xRight)) = g := by
  unfold recoverG f01
  unfold coefficient at *
  apply (div_eq_iff hc).2
  ring

theorem endpoint_recovery (g xLeft xRight : ℝ) (hg : 0 < g) (hg1 : g < 1) :
    recoverLeft (g*(1-xLeft)) g = xLeft ∧
    recoverRight ((1-g)*(1-xRight)) g = xRight := by
  have h1 : g ≠ 0 := ne_of_gt hg
  have h2 : 1-g ≠ 0 := ne_of_gt (by linarith)
  constructor
  · unfold recoverLeft
    field_simp [h1]
    ring
  · unfold recoverRight
    field_simp [h2]
    ring

theorem endpoint_uniqueness (g g' xLeft xLeft' xRight xRight' N SL SR SE : ℝ)
    (hg : 0 < g) (hg1 : g < 1) (hg' : 0 < g') (hg1' : g' < 1)
    (hc : 0 < coefficient N SL SR)
    (ha : g*(1-xLeft) = g'*(1-xLeft'))
    (hb : (1-g)*(1-xRight) = (1-g')*(1-xRight'))
    (hF : f01 g xLeft xRight N SL SR SE =
      f01 g' xLeft' xRight' N SL SR SE) :
    g=g' ∧ xLeft=xLeft' ∧ xRight=xRight' := by
  have hnon : coefficient N SL SR ≠ 0 := ne_of_gt hc
  have h1 := inheritance_recovery g xLeft xRight N SL SR SE hnon
  have h2 := inheritance_recovery g' xLeft' xRight' N SL SR SE hnon
  rw [hF,ha,hb] at h1
  have hgg : g=g' := h1.symm.trans h2
  subst g'
  have hleft : xLeft=xLeft' := by
    have hh := congrArg (fun z : ℝ => recoverLeft z g) ha
    rw [(endpoint_recovery g xLeft xRight hg hg1).1,
      (endpoint_recovery g xLeft' xRight' hg hg1).1] at hh
    exact hh
  have hright : xRight=xRight' := by
    have hh := congrArg (fun z : ℝ => recoverRight z g) hb
    rw [(endpoint_recovery g xLeft xRight hg hg1).2,
      (endpoint_recovery g xLeft' xRight' hg hg1).2] at hh
    exact hh
  exact ⟨rfl,hleft,hright⟩

theorem weighted_recurrence (x y ratio pref : ℝ) (hx : x ≠ 0)
    (h : ratio = (1-y)*x/(pref*(1-x))) (hpref : pref ≠ 0)
    (hx1 : x ≠ 1) :
    weightedStep ratio pref x = y := by
  unfold weightedStep
  rw [h]
  field_simp [hx,hpref,sub_ne_zero.mpr hx1.symm]
  ring

theorem linear_cf_identity (g xLeft xRight N SL SR SE : ℝ) :
    f01 g xLeft xRight N SL SR SE =
      SR/3 + g*coefficient N SL SR +
      2*g*(1-xLeft)*SL/3 - (1-g)*(1-xRight)*SE/3 := by
  unfold f01 coefficient
  ring

theorem interior_one (z : ℕ → ℝ) (a c x : ℕ) (h : a+1 < c)
    (hx : x ≠ a ∧ x ≠ a+1 ∧ x ≠ c ∧ x ≠ c+1) :
    singles z a (c+1) (a+1) c x + singles z (a+1) c a (c+1) x -
    singles z a c (a+1) (c+1) x - singles z (a+1) (c+1) a c x = 0 := by
  rcases (show x < a ∨ (a+1 < x ∧ x < c) ∨ c+1 < x by omega) with h1|h1|h1 <;>
    simp (disch := omega) only [singles, pairCF, min_eq_left, min_eq_right,
      max_eq_left, max_eq_right, ite_eq_left, ite_eq_right] <;> ring

theorem interior_two (z : ℕ → ℝ) (a c x y : ℕ) (h : a+1 < c) (hxy : x < y)
    (hx : x ≠ a ∧ x ≠ a+1 ∧ x ≠ c ∧ x ≠ c+1)
    (hy : y ≠ a ∧ y ≠ a+1 ∧ y ≠ c ∧ y ≠ c+1) :
    pairCF z a (c+1) x y + pairCF z (a+1) c x y -
    pairCF z a c x y - pairCF z (a+1) (c+1) x y =
    if x < a ∧ c+1 < y then seg z (a+1) c * (1-z a)*(1-z c)/3 else 0 := by
  have he : seg z a c = z a * seg z (a+1) c := Finset.prod_eq_prod_Ico_succ_bot (by omega) z
  have hr : seg z (a+1) (c+1) = seg z (a+1) c * z c := Finset.prod_Ico_succ_top h.le z
  have hboth : seg z a (c+1) = seg z a c * z c := Finset.prod_Ico_succ_top (by omega) z
  rcases (show x < a ∨ (a+1 < x ∧ x < c) ∨ c+1 < x by omega) with h1|h1|h1 <;>
    rcases (show y < a ∨ (a+1 < y ∧ y < c) ∨ c+1 < y by omega) with h2|h2|h2 <;>
    try omega
  all_goals
    simp (disch := omega) only [pairCF, min_eq_left, min_eq_right, max_eq_left,
      max_eq_right, ite_eq_left, ite_eq_right, hboth, he, hr]
    ring

theorem interior_sum (z : ℕ → ℝ) (N a c : ℕ) (h : a+1 < c) (hc : c+1 < N) :
    interior z N a c = (a : ℝ) * (N-c-2 : ℝ) * seg z (a+1) c * (1-z a)*(1-z c)/3 := by
  let s := others N a (a+1) c (c+1)
  have h0 : pairCF z a (c+1) (a+1) c + pairCF z (a+1) c a (c+1) -
      pairCF z a c (a+1) (c+1) - pairCF z (a+1) (c+1) a c = 0 := by
    simp (disch := omega) only [pairCF, min_eq_left, min_eq_right, max_eq_left,
      max_eq_right, ite_eq_right]
    ring
  have h1 := Finset.sum_congr (s₁ := s) (s₂ := s) rfl
    (fun x hx => interior_one z a c x h (Finset.mem_filter.mp hx).2)
  have h2 := Finset.sum_congr (s₁ := pairs s) (s₂ := pairs s) rfl
    (fun p hp => interior_two z a c p.1 p.2 h (Finset.mem_filter.mp hp).2
      (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).2
      (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2).2)
  have count : (pairs s).filter (fun p => p.1 < a ∧ c+1 < p.2) =
      Finset.range a ×ˢ Finset.Ico (c+2) N := by
    ext p
    simp only [pairs, s, others, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_Ico]
    omega
  rw [← Finset.sum_filter, count, Finset.sum_const, Finset.card_product,
    Finset.card_range, Nat.card_Ico, nsmul_eq_mul, Nat.cast_mul, Nat.cast_sub (by omega : c+2 ≤ N),
    Nat.cast_add, Nat.cast_ofNat] at h2
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const_zero] at h1 h2
  dsimp only [interior, aggregate, s] at *
  linarith

theorem wrap_one (z : ℕ → ℝ) (b m x : ℕ) (hb : 0 < b) (hc : b+1 < m)
    (hx : 0 < x ∧ x < m ∧ x ≠ b ∧ x ≠ b+1) :
    singles z 0 b (b+1) m x + singles z (b+1) m 0 b x -
    singles z 0 (b+1) b m x - singles z b m 0 (b+1) x =
    (1-z b)*(1 + if x < b then seg z x b else seg z (b+1) x) := by
  have he : seg z b (b+1) = z b := by simp [seg]
  rcases (show x < b ∨ b+1 < x by omega) with h|h
  · have hl : seg z x (b+1) = seg z x b * z b := Finset.prod_Ico_succ_top h.le z
    simp (disch := omega) only [singles, pairCF, min_eq_left, min_eq_right,
      max_eq_left, max_eq_right, ite_eq_left, ite_eq_right, he, hl]
    ring
  · have hr : seg z b x = z b * seg z (b+1) x := Finset.prod_eq_prod_Ico_succ_bot (by omega) z
    simp (disch := omega) only [singles, pairCF, min_eq_left, min_eq_right,
      max_eq_left, max_eq_right, ite_eq_left, ite_eq_right, he, hr]
    ring

theorem wrap_two (z : ℕ → ℝ) (b m x y : ℕ)
    (hxy : x < y) (hx : 0 < x ∧ x < m ∧ x ≠ b ∧ x ≠ b+1)
    (hy : 0 < y ∧ y < m ∧ y ≠ b ∧ y ≠ b+1) :
    pairCF z 0 b x y + pairCF z (b+1) m x y -
    pairCF z 0 (b+1) x y - pairCF z b m x y =
    (1-z b)/3 * (if y < b then 2*seg z y b else if b+1 < x then
      2*seg z (b+1) x else seg z x b + seg z (b+1) y) := by
  have hl (i : ℕ) (hi : i ≤ b) : seg z i (b+1) = seg z i b * z b :=
    Finset.prod_Ico_succ_top hi z
  have hr (i : ℕ) (hi : b < i) : seg z b i = z b * seg z (b+1) i :=
    Finset.prod_eq_prod_Ico_succ_bot hi z
  rcases (show y < b ∨ b+1 < x ∨ (x < b ∧ b+1 < y) by omega) with h|h|h <;>
    simp (disch := omega) only [pairCF, min_eq_left, min_eq_right, max_eq_left,
      max_eq_right, ite_eq_left, ite_eq_right, hl, hr] <;> ring

theorem wrap_lower (z : ℕ → ℝ) (b m : ℕ) (hb : 0 < b) (hc : b+1 < m)
    (hz : ∀ i, 0 ≤ z i) (hle : z b ≤ 1) :
    2*(1-z b) ≤ wrap z b m := by
  let s := others (m+1) 0 b (b+1) m
  have mem (x : ℕ) (hx : x ∈ s) : 0 < x ∧ x < m ∧ x ≠ b ∧ x ≠ b+1 := by
    simp only [s, others, Finset.mem_filter, Finset.mem_range] at hx
    omega
  have np (x y : ℕ) : 0 ≤ seg z x y := Finset.prod_nonneg fun i _ => hz i
  have nb := sub_nonneg.mpr hle
  have h0 : pairCF z 0 b (b+1) m + pairCF z (b+1) m 0 b -
      pairCF z 0 (b+1) b m - pairCF z b m 0 (b+1) = 2*(1-z b) := by
    have he : seg z b (b+1) = z b := by simp [seg]
    simp (disch := omega) only [pairCF, min_eq_left, min_eq_right, max_eq_left,
      max_eq_right, ite_eq_left, ite_eq_right, he]
    ring
  have h1 : 0 ≤ ∑ x ∈ s, (singles z 0 b (b+1) m x + singles z (b+1) m 0 b x -
      singles z 0 (b+1) b m x - singles z b m 0 (b+1) x) := by
    apply Finset.sum_nonneg
    intro x hx
    rw [wrap_one z b m x hb hc (mem x hx)]
    apply mul_nonneg nb
    apply add_nonneg zero_le_one
    split <;> apply np
  have h2 : 0 ≤ ∑ p ∈ pairs s, (pairCF z 0 b p.1 p.2 + pairCF z (b+1) m p.1 p.2 -
      pairCF z 0 (b+1) p.1 p.2 - pairCF z b m p.1 p.2) := by
    apply Finset.sum_nonneg
    intro p hp
    obtain ⟨hmem,hxy⟩ := Finset.mem_filter.mp hp
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hmem
    rw [wrap_two z b m p.1 p.2 hxy (mem _ hx) (mem _ hy)]
    apply mul_nonneg (div_nonneg nb (by norm_num))
    split_ifs
    · exact mul_nonneg (by norm_num) (np _ _)
    · exact mul_nonneg (by norm_num) (np _ _)
    · exact add_nonneg (np _ _) (np _ _)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at h1 h2
  dsimp only [wrap, aggregate, s] at *
  linarith

theorem rectangle (F : ℕ → ℕ → ℝ) (a b c d : ℕ) (hab : a ≤ b) (hcd : c ≤ d) :
    (∑ i ∈ Finset.Ico a b, ∑ j ∈ Finset.Ico c d, diff F i j) =
    F a d + F b c - F a c - F b d := by
  have row (i : ℕ) : (∑ j ∈ Finset.Ico c d, diff F i j) =
      (F (i+1) c - F (i+1) d) - (F i c - F i d) := by
    have h := Finset.sum_Ico_sub (fun j => F i j - F (i+1) j) hcd
    simp only [diff, Finset.sum_sub_distrib, Finset.sum_add_distrib] at *
    linarith
  simp_rw [row]
  rw [Finset.sum_Ico_sub (fun i => F i c - F i d) hab]
  ring

theorem rectangle_margin (F : ℕ → ℕ → ℝ) (N : ℕ) (δ : ℝ) (h : Margins F N δ)
    (a b c d : ℕ) (hab : a ≤ b) (hbc : b < c) (hcd : c < d) (hd : d ≤ N)
    (hr : 0 < a ∨ d < N) :
    0 ≤ F a d + F b c - F a c - F b d ∧
    (a < b → a = 0 ∨ d = N → δ ≤ F a d + F b c - F a c - F b d) := by
  rw [← rectangle F a b c d hab hcd.le]
  have good (i : ℕ) (hi : i ∈ Finset.Ico a b) (j : ℕ) (hj : j ∈ Finset.Ico c d) :
      0 ≤ diff F i j ∧ (i = 0 ∨ j+1 = N → δ ≤ diff F i j) := by
    rw [Finset.mem_Ico] at hi hj
    exact h.2 i j (by omega) (by omega) (by omega)
  have rows (i : ℕ) (hi : i ∈ Finset.Ico a b) : 0 ≤ ∑ j ∈ Finset.Ico c d, diff F i j :=
    Finset.sum_nonneg fun j hj => (good i hi j hj).1
  refine ⟨Finset.sum_nonneg rows, ?_⟩
  intro hab' he
  have ha : a ∈ Finset.Ico a b := Finset.mem_Ico.mpr ⟨le_rfl, hab'⟩
  have hm : d-1 ∈ Finset.Ico c d := Finset.mem_Ico.mpr (by omega)
  exact ((good a ha (d-1) hm).2 (by omega)).trans
    ((Finset.single_le_sum (f := diff F a) (fun j hj => (good a ha j hj).1) hm).trans
      (Finset.single_le_sum rows ha))

theorem crossing_bounds (F : ℕ → ℕ → ℝ) (N : ℕ) (δ : ℝ) (h : Margins F N δ)
    (a b c d : ℕ) (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < N) :
    F a c + F b d + (if a = 0 then δ else 0) ≤
      min (F a b + F c d) (F a d + F b c) := by
  have h1 := rectangle_margin F N δ h a b c d hab.le hbc hcd hd.le (Or.inr hd)
  have h2 := rectangle_margin F N δ h b c d N hbc.le hcd hd le_rfl (Or.inl (by omega))
  have h3 := rectangle_margin F N δ h 0 a b c (Nat.zero_le _) hab hbc (by omega) (Or.inr (by omega))
  rw [h.1 b (by omega), h.1 c (by omega)] at h2
  split
  · next ha =>
      have h4 := h1.2 hab (Or.inl ha)
      have h5 := h2.2 hbc (Or.inr rfl)
      apply le_min <;> linarith [h3.1]
  · apply le_min <;> linarith [h1.1,h2.1,h3.1]

theorem chord_witness (F : ℕ → ℕ → ℝ) (N : ℕ) (δ : ℝ) (h : Margins F N δ)
    (i j : ℕ) (hi : i+1 < j) (hj : j < N) (hwrap : 0 < i ∨ j+1 < N) :
    ∃ b c d, 0 < b ∧ b < c ∧ c < d ∧ d < N ∧
      ((i = 0 ∧ j = c) ∨ (i = b ∧ j = d)) ∧
      F 0 c + F b d + δ ≤ min (F 0 b + F c d) (F 0 d + F b c) := by
  by_cases hz : i = 0
  · refine ⟨1, j, j+1, by omega, by omega, by omega, by omega, Or.inl ⟨hz,rfl⟩, ?_⟩
    simpa using crossing_bounds F N δ h 0 1 j (j+1) (by omega) (by omega) (by omega) (by omega)
  · refine ⟨i, i+1, j, by omega, by omega, hi, hj, Or.inr ⟨rfl,rfl⟩, ?_⟩
    simpa using crossing_bounds F N δ h 0 i (i+1) j (by omega) (by omega) hi hj

theorem noise_separation (a b c x y z ε δ : ℝ)
    (low : a ≤ 0) (high : δ ≤ b) (err : 8*ε < δ)
    (ha : |x-a| ≤ 4*ε) (hb : |y-b| ≤ 4*ε)
    (hc : |z-c| ≤ 4*ε) (hc' : δ ≤ c) :
    x < min y z := by
  apply lt_min <;> linarith [(abs_le.mp ha).2, (abs_le.mp hb).1, (abs_le.mp hc).1]

theorem parent_sum {ι : Type} (s : Finset ι) (t u v : ι → ℝ)
    (g x y : ℝ) :
    (∑ i ∈ s, (g*(1-2*x*t i/3) + (1-g)*(u i-(1-y)*v i)/3)) =
    g*((s.card : ℝ)-2*x*(∑ i ∈ s, t i)/3) +
      (1-g)*((∑ i ∈ s, u i)-(1-y)*(∑ i ∈ s, v i))/3 := by
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem middle_sum_seven (x y z a b : ℝ) (hx : 0 < x) (hx1 : x < 1)
    (hy : 0 < y) (hy1 : y < 1) (hz : 0 < z) (hz1 : z < 1)
    (ha : 0 < a) (hb : 0 < b) :
    let L3 := 2*a*x*(1-y)/3
    let L4 := a*x*y*(1-z)/3
    let R2 := b*y*z*(1-x)/3
    let R3 := 2*b*z*(1-y)/3
    let M := 2*y*(1-x)*(1-z)/3
    3*M/(2*(2*L4/L3)*(2*R2/R3)) = sevenScalar y := by
  dsimp [sevenScalar]
  field_simp

theorem middle_sum_large (x y z a b c : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hy1 : y < 1) (hz : 0 < z) (hz1 : z < 1)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let L3 := (c+1)*a*x*(1-y)/3
    let L4 := c*a*x*y*(1-z)/3
    let R3 := 2*b*z*(1-y)/3
    let R4 := 3*b*(1-z)/3
    (c+1)/c*(L4/L3) = crossLeft y z ∧ 3/2*(R3/R4) = crossRight y z := by
  dsimp [crossLeft, crossRight]
  constructor <;> field_simp

theorem four_family (a b g : ℝ) (ha : 0 < a) (hb : 0 < b) (hl : a < g) (hr : g < 1-b) :
    0 < g ∧ g < 1 ∧ 0 < recoverLeft a g ∧ recoverLeft a g < 1 ∧
      0 < recoverRight b g ∧ recoverRight b g < 1 ∧
      g*(1-recoverLeft a g) = a ∧ (1-g)*(1-recoverRight b g) = b := by
  have hg : 0 < g := by linarith
  have h1 : 0 < 1-g := by linarith
  have hx := (div_lt_one hg).mpr hl
  have hy := (div_lt_one h1).mpr (show b < 1-g by linarith)
  unfold recoverLeft recoverRight
  refine ⟨hg, by linarith, by linarith, sub_lt_self _ (div_pos ha hg), by linarith,
    sub_lt_self _ (div_pos hb h1), ?_, ?_⟩ <;> field_simp <;> ring

end GeneralCycle
