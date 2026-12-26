module

public import AffineSP.Defs

public section

namespace AffineSP

private theorem between_optimal {I : Type} (a b : I → ℚ) (u v t : ℚ) (i : I)
    (hu : optimalAt a b u i) (hv : optimalAt a b v i) (hut : u ≤ t) (htv : t ≤ v) :
    optimalAt a b t i := by
  intro j
  have hleft := hu j
  have hright := hv j
  by_cases h : b i ≤ b j
  · have hm := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hut)
    nlinarith
  · have hm := mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (sub_nonneg.mpr htv)
    nlinarith

private theorem interior_tie {I : Type} (a b : I → ℚ) (u v x : ℚ) (base i : I)
    (hu : optimalAt a b u base) (hv : optimalAt a b v base)
    (hx : u < x ∧ x < v) (hi : optimalAt a b x i) :
    a i = a base ∧ b i = b base := by
  have he : a i + b i * x = a base + b base * x :=
    le_antisymm (hi base) ((between_optimal a b u v x base hu hv hx.1.le hx.2.le) i)
  have hl := hu i
  have hr := hv i
  rcases lt_trichotomy (b i) (b base) with hb | hb | hb
  · have hm := mul_pos (sub_pos.mpr hb) (sub_pos.mpr hx.2)
    exfalso
    nlinarith
  · exact ⟨by nlinarith [congrArg (· * x) hb], hb⟩
  · have hm := mul_pos (sub_pos.mpr hb) (sub_pos.mpr hx.1)
    exfalso
    nlinarith

theorem constant_open_cell {I : Type} (a b : I → ℚ) (u v : ℚ) (base : I)
    (hu : optimalAt a b u base) (hv : optimalAt a b v base)
    (x y : ℚ) (hx : u < x ∧ x < v) (hy : u < y ∧ y < v) :
    ∀ i, optimalAt a b x i ↔ optimalAt a b y i := by
  intro i
  constructor
  · intro hi j
    obtain ⟨ha, hb⟩ := interior_tie a b u v x base i hu hv hx hi
    rw [ha, hb]
    exact between_optimal a b u v y base hu hv hy.1.le hy.2.le j
  · intro hi j
    obtain ⟨ha, hb⟩ := interior_tie a b u v y base i hu hv hy hi
    rw [ha, hb]
    exact between_optimal a b u v x base hu hv hx.1.le hx.2.le j

private theorem slope_break_exists {I : Type} [Fintype I] (a b : I → ℚ) (x y : ℚ)
    (hxy : x ≤ y) (i : I) (hx : optimalAt a b x i) (hy : ¬ optimalAt a b y i) :
    ∃ t ∈ Set.Icc x y, ∃ j, optimalAt a b t i ∧ optimalAt a b t j ∧ b i ≠ b j := by
  classical
  unfold optimalAt at hy
  push Not at hy
  obtain ⟨j, hj⟩ := hy
  have hb : b j < b i := by
    by_contra! hn
    have hm := mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hxy)
    have hh := hx j
    nlinarith
  let J := Finset.univ.filter (fun j => b j < b i)
  let cross (j : I) := (a j - a i) / (b i - b j)
  have hJ : J.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image J cross hJ
  have hk' : b k < b i := (Finset.mem_filter.mp hk).2
  have hx' (j : I) (hj : b j < b i) : x ≤ cross j := by
    apply (le_div_iff₀ (sub_pos.mpr hj)).mpr
    have hh := hx j
    linarith
  refine ⟨cross k, ⟨hx' k hk', ?_⟩, k, ?_⟩
  · have ht : cross j < y := by
      apply (div_lt_iff₀ (sub_pos.mpr hb)).mpr
      linarith
    exact ((hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)).trans ht.le)
  · have hopt : optimalAt a b (cross k) i := by
      intro j
      by_cases hj : b j < b i
      · have hle := hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
        have hm := (le_div_iff₀ (sub_pos.mpr hj)).mp hle
        linarith
      · have hm := mul_nonneg (sub_nonneg.mpr (le_of_not_gt hj)) (sub_nonneg.mpr (hx' k hk'))
        have hbase := hx j
        nlinarith
    have htie : a i + b i * cross k = a k + b k * cross k := by
      have he := div_mul_cancel₀ (a k - a i) (sub_ne_zero.mpr (ne_of_gt hk'))
      change cross k * (b i - b k) = a k - a i at he
      linarith
    exact ⟨hopt, fun j => htie ▸ hopt j, ne_of_gt hk'⟩

theorem breakpoint_partition {I : Type} [Fintype I] (a b : I → ℚ) (lo hi : ℚ)
    (_h : lo ≤ hi) :
    ∃ points : Finset ℚ,
      (∀ t : ℚ, t ∈ points ↔
        lo < t ∧ t < hi ∧ ∃ i j, optimalAt a b t i ∧ optimalAt a b t j ∧ b i ≠ b j) ∧
      ∀ x y : ℚ, lo < x → x ≤ y → y < hi →
        (∀ p ∈ points, p < x ∨ y < p) →
        ∀ i, optimalAt a b x i ↔ optimalAt a b y i := by
  classical
  let intersections : Finset ℚ := (Finset.univ : Finset (I × I)).image
    (fun ij => (a ij.2 - a ij.1) / (b ij.1 - b ij.2))
  let isBreak (t : ℚ) := lo < t ∧ t < hi ∧
    ∃ i j, optimalAt a b t i ∧ optimalAt a b t j ∧ b i ≠ b j
  let points := intersections.filter isBreak
  have hp (t : ℚ) : t ∈ points ↔ isBreak t := by
    rw [Finset.mem_filter]
    refine ⟨And.right, fun ht => ⟨?_, ht⟩⟩
    obtain ⟨_, _, i, j, hi, hj, hn⟩ := ht
    have he := le_antisymm (hi j) (hj i)
    refine Finset.mem_image.mpr ⟨(i,j), Finset.mem_univ _, ?_⟩
    apply (div_eq_iff (sub_ne_zero.mpr hn)).mpr
    linarith
  refine ⟨points, hp, ?_⟩
  intro x y hl hxy hr hnone i
  constructor
  · intro hx
    by_contra hy
    obtain ⟨t, ht, j, hi, hj, hn⟩ := slope_break_exists a b x y hxy i hx hy
    have hm := (hp t).mpr ⟨hl.trans_le ht.1, ht.2.trans_lt hr, i, j, hi, hj, hn⟩
    exact (hnone t hm).elim (fun h => (not_lt_of_ge ht.1) h) (fun h => (not_lt_of_ge ht.2) h)
  · intro hy
    by_contra hx
    have reflect (t : ℚ) (i : I) :
        optimalAt a (fun j => -b j) t i ↔ optimalAt a b (-t) i := by
      simp [optimalAt, neg_mul, mul_neg]
    obtain ⟨t, ht, j, hi, hj, hn⟩ := slope_break_exists a (fun j => -b j) (-y) (-x)
      (neg_le_neg hxy) i
      ((reflect (-y) i).mpr (by simpa using hy))
      (fun h => hx (by simpa using (reflect (-x) i).mp h))
    have ht₁ : x ≤ -t := by have hh := ht.2; linarith
    have ht₂ : -t ≤ y := by have hh := ht.1; linarith
    have hm := (hp (-t)).mpr ⟨hl.trans_le ht₁, ht₂.trans_lt hr, i, j,
      (reflect t i).mp hi, (reflect t j).mp hj, fun h => hn (congrArg Neg.neg h)⟩
    exact (hnone (-t) hm).elim (fun h => (not_lt_of_ge ht₁) h) (fun h => (not_lt_of_ge ht₂) h)

end AffineSP
