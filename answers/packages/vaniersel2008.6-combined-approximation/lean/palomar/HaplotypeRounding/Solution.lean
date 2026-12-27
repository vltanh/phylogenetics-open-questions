module

public import HaplotypeRounding.Defs

public section

namespace HaplotypeRounding

open scoped BigOperators

variable {m : ℕ}

private theorem complement_unique (g : Genotype m) {u v w : Haplotype m}
    (hv : explains g u v) (hw : explains g u w) : v = w := by
  funext i
  have a := hv i
  have b := hw i
  by_cases hi : g i = 2
  · simp only [hi, ite_true] at a b
    cases hu : u i <;> cases vv : v i <;> cases ww : w i <;> simp_all
  · simp only [hi, ite_false] at a b
    have equate := a.2.trans b.2.symm
    cases vv : v i <;> cases ww : w i <;> simp [bit, vv, ww] at equate ⊢

private theorem explains_swap (g : Genotype m) {u v : Haplotype m}
    (h : explains g u v) : explains g v u := by
  intro i
  have ih := h i
  by_cases hi : g i = 2
  · simpa [hi, ne_comm] using ih
  · simpa [hi, and_comm] using ih

private theorem pair_parts (g : Genotype m) {e : Pair m} (he : e ∈ pairs g) :
    explains g e.1 e.2 ∧ oriented g e.1 := by
  classical
  unfold pairs at he
  exact (Finset.mem_filter.mp he).2

/-- The oriented complementary pairs have distinct endpoints and form a matching. -/
theorem complement_matching (g : Genotype m) :
    (∀ e ∈ pairs g, e.1 ≠ e.2) ∧
    ∀ e ∈ pairs g, ∀ f ∈ pairs g, e ≠ f → disjointEnds e f := by
  constructor
  · intro e he same
    obtain ⟨expl, i, het, _, _⟩ := pair_parts g he
    have h := expl i
    simp [het, same] at h
  · intro e he f hf different
    obtain ⟨ee, i, hi, mini, pivotE⟩ := pair_parts g he
    obtain ⟨ef, j, hj, minj, pivotF⟩ := pair_parts g hf
    have samePivot : i = j := by
      rcases lt_trichotomy i j with ij | eq | ji
      · exact False.elim (minj i ij hi)
      · exact eq
      · exact False.elim (mini j ji hj)
    subst j
    have otherE : e.2 i = true := by
      have et := ee i
      simpa [hi, pivotE] using et
    have otherF : f.2 i = true := by
      have ft := ef i
      simpa [hi, pivotF] using ft
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro eq
      exact different (Prod.ext eq (complement_unique g ee (eq.symm ▸ ef)))
    · intro eq
      have ev := congrFun eq i
      simp [pivotE, otherF] at ev
    · intro eq
      have ev := congrFun eq i
      simp [otherE, pivotF] at ev
    · intro eq
      exact different (Prod.ext (complement_unique g (explains_swap g ee)
        (eq.symm ▸ explains_swap g ef)) eq)

private theorem product_mean {M : ℕ} (hM : 0 < (M : ℝ)) (f : Fin M → ℝ)
    (hf : ∀ i, 0 ≤ f i) : (∏ i, f i) ≤ ((∑ i, f i) / (M : ℝ)) ^ M := by
  have root := Real.geom_mean_le_arith_mean Finset.univ (fun _ : Fin M => (1 : ℝ)) f
    (by simp) (by simpa using hM) (fun i _ => hf i)
  simp only [Real.rpow_one, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at root
  have raised := pow_le_pow_left₀ (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => hf i) _) root M
  rwa [← Real.rpow_mul_natCast (Finset.prod_nonneg fun i _ => hf i), inv_mul_cancel₀ hM.ne',
    Real.rpow_one] at raised

/-- Failure bounds for a matching indexed by a padded array of pair weights. -/
theorem row_failure_bound {M : ℕ} (hM : 0 < (M : ℝ)) (a : ℝ) (ha : 0 ≤ a)
    (y p q : Fin M → ℝ)
    (hy : ∀ i, 0 ≤ y i) (sumY : ∑ i, y i = 1)
    (hp : ∀ i, min 1 (a * y i) ≤ p i ∧ p i ≤ 1)
    (hq : ∀ i, min 1 (a * y i) ≤ q i ∧ q i ≤ 1) :
    (∏ i, (1 - p i * q i)) + (∏ i, ((1 - p i) * (1 - q i))) ≤ phi M a := by
  have pNonneg (i : Fin M) : 0 ≤ p i :=
    (le_min zero_le_one (mul_nonneg ha (hy i))).trans (hp i).1
  have qNonneg (i : Fin M) : 0 ≤ q i :=
    (le_min zero_le_one (mul_nonneg ha (hy i))).trans (hq i).1
  have sumAY : ∑ i, a * y i = a := by rw [← Finset.mul_sum, sumY, mul_one]
  by_cases hit : ∃ i, 1 ≤ a * y i
  · obtain ⟨i, hi⟩ := hit
    have peq := le_antisymm (hp i).2 (by simpa [min_eq_left hi] using (hp i).1)
    have qeq := le_antisymm (hq i).2 (by simpa [min_eq_left hi] using (hq i).1)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [peq, qeq]),
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [peq, qeq]), add_zero]
    unfold phi
    split
    next small =>
      have fraction : a / (M : ℝ) ≤ 1 := (div_le_one hM).mpr small.le
      have square : (a / (M : ℝ)) ^ 2 ≤ 1 := by
        nlinarith only [mul_nonneg (div_nonneg ha hM.le) (sub_nonneg.mpr fraction), fraction]
      exact add_nonneg (pow_nonneg (sub_nonneg.mpr square) _)
        (pow_nonneg (sub_nonneg.mpr fraction) _)
    next _ => exact le_rfl
  · push Not at hit
    have oneSum : ∑ _ : Fin M, (1 : ℝ) = M := by simp
    have nonempty : Finset.Nonempty (Finset.univ : Finset (Fin M)) :=
      ⟨⟨0, by exact_mod_cast hM⟩, Finset.mem_univ _⟩
    have scaleBound : a < (M : ℝ) := by
      rw [← sumAY, ← oneSum]
      exact Finset.sum_lt_sum_of_nonempty nonempty (fun i _ => hit i)
    have lowerP (i : Fin M) : a * y i ≤ p i := by
      simpa [min_eq_right (hit i).le] using (hp i).1
    have lowerQ (i : Fin M) : a * y i ≤ q i := by
      simpa [min_eq_right (hit i).le] using (hq i).1
    have first (i : Fin M) : 0 ≤ 1 - (a * y i) ^ 2 := by
      have leSquare := mul_le_mul (hit i).le (hit i).le (mul_nonneg ha (hy i)) zero_le_one
      nlinarith only [leSquare]
    have second (i : Fin M) : 0 ≤ 1 - a * y i := sub_nonneg.mpr (hit i).le
    have squares : 1 ≤ (M : ℝ) * ∑ i, y i ^ 2 := by
      simpa [sumY] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin M => (1 : ℝ)) y
    have average : (∑ i, (1 - (a * y i) ^ 2)) / (M : ℝ) ≤ 1 - (a / (M : ℝ)) ^ 2 := by
      rw [Finset.sum_sub_distrib, oneSum]
      simp_rw [mul_pow, ← Finset.mul_sum]
      apply (div_le_iff₀ hM).2
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_left squares (sq_nonneg a)]
    have firstBound : (∏ i, (1 - p i * q i)) ≤ (1 - (a / (M : ℝ)) ^ 2) ^ M := by
      calc
        _ ≤ ∏ i, (1 - (a * y i) ^ 2) := by
          apply Finset.prod_le_prod₀
          · intro i _
            have := mul_le_mul (hp i).2 (hq i).2 (qNonneg i) zero_le_one
            linarith
          · intro i _
            have := mul_le_mul (lowerP i) (lowerQ i) (mul_nonneg ha (hy i)) (pNonneg i)
            nlinarith only [this]
        _ ≤ _ := (product_mean hM _ first).trans <|
          pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg fun i _ => first i) hM.le) average M
    have secondBound : (∏ i, ((1 - p i) * (1 - q i))) ≤ (1 - a / (M : ℝ)) ^ (2 * M) := by
      have mean := product_mean hM (fun i => 1 - a * y i) second
      rw [Finset.sum_sub_distrib, oneSum, sumAY, sub_div, div_self hM.ne'] at mean
      calc
        _ ≤ ∏ i, (1 - a * y i) ^ 2 := by
          apply Finset.prod_le_prod₀
          · exact fun i _ => mul_nonneg (sub_nonneg.mpr (hp i).2) (sub_nonneg.mpr (hq i).2)
          · intro i _
            rw [pow_two]
            exact mul_le_mul (sub_le_sub_left (lowerP i) 1) (sub_le_sub_left (lowerQ i) 1)
              (sub_nonneg.mpr (hq i).2) (second i)
        _ = (∏ i, (1 - a * y i)) ^ 2 := by rw [Finset.prod_pow]
        _ ≤ _ := by
          rw [Nat.mul_comm, pow_mul]
          exact pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => second i) mean 2
    simpa [phi, scaleBound] using add_le_add firstBound secondBound

/-- At least one conditional decision does not increase its expected repair potential. -/
theorem conditional_repair (p before without withVertex : ℝ)
    (probability : 0 ≤ p ∧ p ≤ 1)
    (expectation : before = (1 - p) * without + p * withVertex) :
    without ≤ before ∨ withVertex ≤ before := by
  rcases le_total without withVertex with h | h
  · exact Or.inl (by nlinarith only [expectation, mul_nonneg probability.1 (sub_nonneg.mpr h)])
  · exact Or.inr (by
      nlinarith only [expectation, mul_nonneg (sub_nonneg.mpr probability.2) (sub_nonneg.mpr h)])

/-- The density bound converts the expected repair budget to an approximation factor. -/
theorem combined_bound (t n L opt a B failure size : ℝ)
    (forcedNonneg : 0 ≤ t) (scaleAtLeastOne : 1 ≤ a) (lpLower : L ≤ opt)
    (densityBound : n ≤ B * opt) (failureNonneg : 0 ≤ failure)
    (budget : size ≤ t + a * (L - t) + n * failure) :
    size ≤ (a + B * failure) * opt := by
  have nonnegativeScale : 0 ≤ a := by linarith
  have lp := mul_le_mul_of_nonneg_left lpLower nonnegativeScale
  have repairs := mul_le_mul_of_nonneg_right densityBound failureNonneg
  have forcedCharge := mul_nonneg (show 0 ≤ a - 1 by linarith) forcedNonneg
  nlinarith only [lp, repairs, forcedCharge, budget]

/-- The exact specialization of the arithmetic bound to the hard (4,3) class. -/
theorem hard_case_bound (size opt : ℝ) (h : size ≤ (2 + density 3 * phi 8 2) * opt) :
    size ≤ (28906587241 : ℝ) / 8589934592 * opt := by
  have exactFactor : 2 + density 3 * phi 8 2 = (28906587241 : ℝ) / 8589934592 := by
    norm_num [density, phi]
  rwa [← exactFactor]

/-- A compatible group is explained by a common haplotype and its row-specific mates. -/
theorem compatible_group_budget (C : Finset (Genotype m)) (good : compatible C) :
    ∃ H : Finset (Haplotype m), feasible C H ∧ H.card ≤ C.card + 1 := by
  classical
  let h : Haplotype m := fun i => decide (∃ g ∈ C, g i = 1)
  let mate : Genotype m → Haplotype m := fun g i => if g i = 2 then !h i else h i
  refine ⟨insert h (C.image mate), ?_, ?_⟩
  · intro g hg
    refine ⟨h, Finset.mem_insert_self _ _, mate g, Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem mate hg), ?_⟩
    intro i
    by_cases het : g i = 2
    · simp [het, mate]
    · have fixed : bit (h i) = g i := by
        by_cases one : g i = 1
        · simp [h, bit, one, show ∃ r ∈ C, r i = 1 from ⟨g, hg, one⟩]
        · have zero : g i = 0 := by omega
          have none : ¬ ∃ r ∈ C, r i = 1 := by
            rintro ⟨r, hr, state⟩
            exact good g hg r hr i ⟨zero, state⟩
          simp [h, bit, zero, none]
      simpa [het, mate] using fixed
  · exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)

private theorem measure_charge (s left right ell : ℕ) (parent : ell + 1 < s)
    (smallLeft : left < s) (smallRight : right < s) (overlap : left + right ≤ s + ell) :
    max 1 (left - ell) + max 1 (right - ell) ≤ max 1 (s - ell) := by
  by_cases hleft : ell < left <;> by_cases hright : ell < right <;> omega

/-- The two allele branches cover the cliques and split the recursion measure. -/
theorem split_largest_group (G : Finset (Genotype m)) (ell : ℕ)
    (hCol : colBound G ell) (hn : ell + 1 < G.card) (i : Fin m)
    (has0 : ∃ g ∈ G, g i = 0) (has1 : ∃ g ∈ G, g i = 1) :
    (∀ C ⊆ G, compatible C → C ⊆ side G i false ∨ C ⊆ side G i true) ∧
    (side G i false).card < G.card ∧ (side G i true).card < G.card ∧
    measure ell (side G i false) + measure ell (side G i true) ≤ measure ell G := by
  classical
  let L := side G i false
  let R := side G i true
  have memL (g : Genotype m) : g ∈ L ↔ g ∈ G ∧ g i ≠ 1 := by simp [L, side, bit]
  have memR (g : Genotype m) : g ∈ R ↔ g ∈ G ∧ g i ≠ 0 := by simp [R, side, bit]
  have cover : L ∪ R = G := by
    ext g
    rw [Finset.mem_union, memL, memR]
    constructor
    · exact fun h => h.elim And.left And.left
    · intro hg
      by_cases zero : g i = 0
      · exact Or.inl ⟨hg, by simp [zero]⟩
      · exact Or.inr ⟨hg, zero⟩
  have common : L ∩ R = G.filter fun g => g i = 2 := by
    ext g
    rw [Finset.mem_inter, memL, memR, Finset.mem_filter]
    generalize h : g i = value
    fin_cases value <;> simp
  have cardL : L.card < G.card := by
    obtain ⟨g, hg, one⟩ := has1
    apply Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · exact fun x hx => (memL x).1 hx |>.1
    · intro h
      exact (memL g).1 (h.symm ▸ hg) |>.2 one
  have cardR : R.card < G.card := by
    obtain ⟨g, hg, zero⟩ := has0
    apply Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · exact fun x hx => (memR x).1 hx |>.1
    · intro h
      exact (memR g).1 (h.symm ▸ hg) |>.2 zero
  have sumCard : L.card + R.card ≤ G.card + ell := by
    have overlap := Finset.card_union_add_card_inter L R
    rw [cover, common] at overlap
    have bound := hCol i
    omega
  refine ⟨?_, cardL, cardR, measure_charge _ _ _ _ hn cardL cardR sumCard⟩
  intro C subset good
  by_cases left : C ⊆ L
  · exact Or.inl left
  · right
    have witness : ∃ g ∈ C, g i = 1 := by
      by_contra! no
      exact left fun g hg => (memL g).2 ⟨subset hg, no g hg⟩
    obtain ⟨g, hg, one⟩ := witness
    exact fun h hh => (memR h).2 ⟨subset hh, fun zero => good h hh g hg i ⟨zero, one⟩⟩

/-- The density bound and descending-group count give the total output budget. -/
theorem grouping_bound (t n groups opt B H T size : ℝ) (positiveT : 0 < T)
    (densityBound : n ≤ B * opt)
    (groupCount : groups ≤ n / T + opt * (H - 1) / 2)
    (sizeBound : size ≤ t + n + groups) :
    size ≤ t + ((1 + 1 / T) * B + (H - 1) / 2) * opt := by
  have divided := div_le_div_of_nonneg_right densityBound positiveT.le
  calc
    size ≤ t + B * opt + B * opt / T + opt * (H - 1) / 2 := by
      linarith only [sizeBound, densityBound, groupCount, divided]
    _ = _ := by ring

end HaplotypeRounding
