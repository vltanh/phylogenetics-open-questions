module
public import EPARateScalerFocus.Defs
import Mathlib.Tactic

@[expose] public noncomputable section
namespace EPARateScalerFocus
open Finset
open scoped Classical

private lemma quarter (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b ≤ 1) :
    a * b ≤ 1 / 4 := by
  nlinarith [sq_nonneg (a - b), mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1 + (a+b) by positivity)]

private lemma row_bound (p : Fin 4 → ℝ) (hn : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (s : Finset (Fin 4)) : ∑ i ∈ s, p i ≤ 1 := by
  rw [← hs]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hn i

private lemma shared (p : Fin 4 → ℝ) (hn : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k)
    (a : 1 / 8 < p i * p j) (b : 1 / 8 < p i * p k) : j = k := by
  by_contra hjk
  have h := row_bound p hn hs {i,j,k}
  rw [sum_insert (by simp [hij,hik]), sum_pair hjk] at h
  linarith [quarter _ _ (hn i) (add_nonneg (hn j) (hn k)) h]

theorem heavy_pair_unique (p : Fin 4 → ℝ) (hn : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (i j k l : Fin 4) (hij : i < j) (hkl : k < l)
    (a : 1 / 8 < p i * p j) (b : 1 / 8 < p k * p l) : (i,j) = (k,l) := by
  have hji := hij.ne'
  have hlk := hkl.ne'
  by_cases hik : i = k
  · subst k
    rw [shared p hn hs hij.ne hkl.ne a b]
  by_cases hil : i = l
  · subst l
    rw [mul_comm] at b
    have := shared p hn hs hij.ne hlk a b
    omega
  by_cases hjk : j = k
  · subst k
    rw [mul_comm] at a
    have := shared p hn hs hji hkl.ne a b
    omega
  by_cases hjl : j = l
  · subst l
    rw [mul_comm] at a b
    rw [shared p hn hs hji hlk a b]
  have h := row_bound p hn hs {i,j,k,l}
  rw [sum_insert (by simp [hij.ne,hik,hil]), sum_insert (by simp [hjk,hjl]),
    sum_pair hkl.ne] at h
  have lower (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 1 / 8 < x * y) :
      1 / 2 < x + y := by
    by_contra! hl
    nlinarith [sq_nonneg (x - y),
      mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ 1 / 2 + (x + y) by positivity)]
  linarith only [lower _ _ (hn i) (hn j) a, lower _ _ (hn k) (hn l) b, h]

/-- A conditional probability bound for disjoint, intact mismatched cherries. -/
theorem cherry_product_bound {J : Type*} (s : Finset J) (u v z : J → Fin 4)
    (p : Fin 4 → Fin 4 → ℝ) (K : ℕ)
    (hn : ∀ a i, 0 ≤ p a i) (hs : ∀ a, ∑ i, p a i = 1)
    (ord : ∀ j ∈ s, u j < v j)
    (rare : ∀ U : Finset (Fin 4 × Fin 4), U.card ≤ 4 →
      K ≤ (s.filter fun j => (u j, v j) ∉ U).card) :
    (2 : ℝ) ^ (2 * s.card + K) * (∏ j ∈ s, p (z j) (u j) * p (z j) (v j)) ≤ 1 := by
  let types := s.image fun j => (u j, v j)
  let H := fun a => types.filter fun x => 1 / 8 < p a x.1 * p a x.2
  have one (a : Fin 4) : (H a).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro x hx y hy
    obtain ⟨hx,h1⟩ := mem_filter.mp hx
    obtain ⟨hy,h2⟩ := mem_filter.mp hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact heavy_pair_unique (p a) (hn a) (hs a) _ _ _ _ (ord i hi) (ord j hj) h1 h2
  let U := univ.biUnion H
  have size : U.card ≤ 4 := by
    calc
      _ ≤ ∑ a, (H a).card := card_biUnion_le
      _ ≤ ∑ _ : Fin 4, 1 := sum_le_sum fun i _ => one i
      _ = _ := by simp
  let w := fun j => p (z j) (u j) * p (z j) (v j)
  let e := fun j => 2 + if (u j, v j) ∉ U then 1 else 0
  have count : 2 * s.card + K ≤ ∑ j ∈ s, e j := by
    unfold e
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm, ← card_filter]
    exact Nat.add_le_add_left (rare U size) _
  have hp (j : J) : 0 ≤ w j := mul_nonneg (hn _ _) (hn _ _)
  have he (j : J) (hj : j ∈ s) : (2 : ℝ) ^ e j * w j ≤ 1 := by
    have pair := ord j hj
    have a := row_bound (p (z j)) (hn _) (hs _) {u j,v j}
    rw [sum_pair pair.ne] at a
    have b : w j ≤ 1 / 4 := quarter _ _ (hn _ _) (hn _ _) a
    unfold e
    split
    next h =>
      have c : w j ≤ 1 / 8 := by
        by_contra! h'
        exact h (mem_biUnion.mpr ⟨z j, mem_univ _, mem_filter.mpr
          ⟨mem_image_of_mem _ hj, h'⟩⟩)
      norm_num
      linarith
    next => norm_num; linarith
  change _ * (∏ j ∈ s, w j) ≤ _
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) count)
    (prod_nonneg fun i _ => hp i)).trans ?_
  rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  refine (prod_induction (s := s) (fun i => (2 : ℝ) ^ e i * w i)
    (fun x => 0 ≤ x ∧ x ≤ 1) ?_ ⟨zero_le_one, le_rfl⟩ ?_).2
  · rintro a b ⟨ha,ha'⟩ ⟨hb,hb'⟩
    exact ⟨mul_nonneg ha hb, (mul_le_mul_of_nonneg_right ha' hb).trans (by simpa using hb')⟩
  · exact fun i hi => ⟨mul_nonneg (by positivity) (hp i), he i hi⟩

/-- Subprobability mixtures include arbitrary dependence among the parent states. -/
theorem cherry_log_bound {Site J X : Type*} [Fintype Site] [Fintype X]
    (s : Site → Finset J) (u v : Site → J → Fin 4) (z : Site → X → J → Fin 4)
    (p : Site → X → Fin 4 → Fin 4 → ℝ) (K : Site → ℕ)
    (w : Site → X → ℝ) (L : Site → ℝ)
    (hn : ∀ i x a b, 0 ≤ p i x a b) (hs : ∀ i x a, ∑ b, p i x a b = 1)
    (ord : ∀ i j, j ∈ s i → u i j < v i j)
    (rare : ∀ i (U : Finset (Fin 4 × Fin 4)), U.card ≤ 4 →
      K i ≤ ((s i).filter fun j => (u i j, v i j) ∉ U).card)
    (hw : ∀ i x, 0 ≤ w i x) (hw' : ∀ i, ∑ x, w i x ≤ 1)
    (hp : ∀ i, 0 < L i)
    (mix : ∀ i, L i ≤ ∑ x, w i x * ∏ j ∈ s i,
      p i x (z i x j) (u i j) * p i x (z i x j) (v i j)) :
    ∑ i, Real.log (L i) ≤ -((∑ i, (2 * (s i).card + K i) : ℕ) : ℝ) * Real.log 2 := by
  let bits := fun i => 2 * (s i).card + K i
  have bound (i : Site) : (2 : ℝ) ^ bits i * L i ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (mix i) (by positivity : 0 ≤ (2 : ℝ) ^ bits i)).trans ?_
    rw [mul_sum]
    refine (sum_le_sum fun x _ => ?_).trans (hw' i)
    rw [mul_left_comm]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (cherry_product_bound (s i) (u i) (v i) (z i x) (p i x) (K i)
        (hn i x) (hs i x) (ord i) (rare i)) (hw i x)
  rw [Nat.cast_sum, neg_mul, sum_mul, ← sum_neg_distrib]
  refine sum_le_sum fun i _ => ?_
  have h := Real.log_le_log (mul_pos (by positivity) (hp i)) (bound i)
  rw [Real.log_mul (by positivity) (hp i).ne', Real.log_pow, Real.log_one] at h
  unfold bits at h
  linarith only [h]

theorem synthetic_score_exclusion (bits : ℕ) (exactScore reported : ℝ)
    (exposure : 26412 ≤ bits)
    (certificate : exactScore ≤ -(bits : ℝ) * Real.log 2)
    (reading : -17103 ≤ reported) :
    exactScore + 1200 < reported := by
  have h : (26412 : ℝ) ≤ bits := by exact_mod_cast exposure
  have lower := mul_le_mul_of_nonneg_right h (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  linarith only [Real.log_two_gt_d9, lower, certificate, reading]

end EPARateScalerFocus
