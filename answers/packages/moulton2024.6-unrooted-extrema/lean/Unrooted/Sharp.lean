module

public import Unrooted.Bounds

@[expose] public section

namespace Unrooted

open scoped BigOperators
noncomputable section

/-- A single explicit tree realizes both the upper Pauplin/FP ratio and Pa-FP gap. -/
theorem pa_extremizer (n : ℕ) (hn : 3 ≤ n) :
    ∃ v : View, v.Valid ∧ v.taxa = n ∧
      pa v = paRatio n * fp v ∧ pa v - fp v = paGap n := by
  have hn1 : 2 ≤ n-1 := by omega
  rcases short_facts (n-1) 1 hn1 (by decide) with ⟨hv,hc,hf,hq⟩
  refine ⟨shortView (n-1) 1, hv, ?_, ?_, ?_⟩
  · simp only [View.taxa, hc, hf]; omega
  · simp only [pa, fp, hq, hc, paRatio]
    have hpos : (0 : ℝ) < (n-1 : ℕ) := by exact_mod_cast (show 0 < n-1 by omega)
    field_simp [ne_of_gt hpos]; ring
  · norm_num [pa, fp, hq, hc, paGap]

/-- A binary caterpillar realizes the upper FP/Pauplin ratio. -/
theorem fp_ratio_extremizer (n : ℕ) (hn : 3 ≤ n) :
    ∃ v : View, v.Valid ∧ v.taxa = n ∧ fp v = fpRatio n * pa v := by
  rcases star_facts 1 (by decide) with ⟨hsv,hsl⟩
  rcases comb_facts (n-2) (Twig.star 1) hsv with ⟨hv,hc,hf,hq⟩
  have he : n-2+1 = n-1 := by omega
  refine ⟨comb (n-2) (Twig.star 1), hv, ?_, ?_⟩
  · simp only [View.taxa, hc, hf, hsl]; omega
  · simp only [fp, pa, hc, hq, he, fpRatio, Nat.cast_pow, Nat.cast_ofNat]
    have hpos : (0 : ℝ) < (n-1 : ℕ) := by exact_mod_cast (show 0 < n-1 by omega)
    have hp : (0 : ℝ) < 2^(n-2) := by positivity
    field_simp [ne_of_gt hpos, ne_of_gt hp]

/-- The reverse additive extremum uses at most four path vertices for all n. -/
theorem fp_gap_extremizer (n : ℕ) (hn : 3 ≤ n) :
    ∃ v : View, v.Valid ∧ v.taxa = n ∧ fp v - pa v = fpGap n := by
  let k := min 4 (n-2)
  have hk : k ≤ n-2 := Nat.min_le_right _ _
  have hfar : 1 ≤ n-(k+1) := by omega
  rcases star_facts (n-(k+1)) hfar with ⟨hsv,hsl⟩
  rcases comb_facts k (Twig.star (n-(k+1))) hsv with ⟨hv,hc,hf,hq⟩
  refine ⟨comb k (Twig.star (n-(k+1))), hv, ?_, ?_⟩
  · simp only [View.taxa, hc, hf, hsl]; omega
  · simp only [fp, pa, hc, hq, Nat.cast_pow, Nat.cast_ofNat]
    by_cases hsmall : n ≤ 5
    · dsimp [k]
      interval_cases n <;> norm_num [fpGap]
    · have h3 : ¬n ≤ 3 := by omega
      have h4 : n ≠ 4 := by omega
      have h5 : n ≠ 5 := by omega
      have hk4 : k = 4 := min_eq_left (by omega)
      norm_num [hk4, fpGap, h3, h4, h5]

theorem weighted_mul_bound {E : Type*} [Fintype E] (a b w : E → ℝ) (K : ℝ)
    (hw : ∀ e, 0 ≤ w e) (h : ∀ e, a e ≤ K * b e) :
    (∑ e, w e*a e) ≤ K * (∑ e, w e*b e) := by
  calc
    (∑ e, w e*a e) ≤ ∑ e, w e*(K*b e) :=
      Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (h e) (hw e))
    _ = K * (∑ e, w e*b e) := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring

theorem weighted_add_bound {E : Type*} [Fintype E] (a b w : E → ℝ) (K : ℝ)
    (hw : ∀ e, 0 ≤ w e) (h : ∀ e, a e-b e ≤ K) :
    (∑ e, w e*a e) - (∑ e, w e*b e) ≤ K * (∑ e, w e) := by
  rw [← Finset.sum_sub_distrib]
  calc
    (∑ e, (w e*a e-w e*b e)) = ∑ e, w e*(a e-b e) := by
      apply Finset.sum_congr rfl; intros; ring
    _ ≤ ∑ e, w e*K :=
      Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (h e) (hw e))
    _ = K * (∑ e, w e) := by rw [← Finset.sum_mul, mul_comm]

/-- Summing the actual edge views gives the source indices and all four bounds. -/
theorem score_bounds {E : Type*} [Fintype E] (n : ℕ) (hn : 3 ≤ n)
    (v : E → View) (hv : ∀ e, (v e).Valid) (ht : ∀ e, (v e).taxa = n)
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    score pa v w ≤ paRatio n * score fp v w ∧
    score fp v w ≤ fpRatio n * score pa v w ∧
    score pa v w - score fp v w ≤ paGap n * (∑ e, w e) ∧
    score fp v w - score pa v w ≤ fpGap n * (∑ e, w e) := by
  have he (e : E) := coefficient_bounds (v e) (hv e) (by simpa [ht e] using hn)
  simp only [ht] at he
  exact ⟨weighted_mul_bound _ _ _ _ hw (fun e => (he e).1),
    weighted_mul_bound _ _ _ _ hw (fun e => (he e).2.1),
    weighted_add_bound _ _ _ _ hw (fun e => (he e).2.2.1),
    weighted_add_bound _ _ _ _ hw (fun e => (he e).2.2.2)⟩

theorem score_scale {E : Type*} [Fintype E] (a : View → ℝ) (v : E → View)
    (w : E → ℝ) (L : ℝ) : score a v (fun e => L*w e) = L*score a v w := by
  unfold score
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros
  ring

theorem score_positive {E : Type*} [Fintype E] (a : View → ℝ) (v : E → View)
    (w : E → ℝ) (ha : ∀ e, 0 < a (v e)) (hw : ∀ e, 0 ≤ w e)
    (hL : 0 < ∑ e, w e) : 0 < score a v w := by
  rcases (Finset.sum_pos_iff_of_nonneg (fun e _ => hw e)).mp hL with ⟨j,hj,hpos⟩
  exact Finset.sum_pos' (fun e _ => mul_nonneg (hw e) (ha e).le)
    ⟨j,hj,mul_pos hpos (ha j)⟩

/-- Literal ratio inequalities, including positivity of both denominators. -/
theorem score_ratio_bounds {E : Type*} [Fintype E] (n : ℕ) (hn : 3 ≤ n)
    (v : E → View) (hv : ∀ e, (v e).Valid) (ht : ∀ e, (v e).taxa = n)
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (hL : 0 < ∑ e, w e) :
    0 < score pa v w ∧ 0 < score fp v w ∧
    score pa v w / score fp v w ≤ paRatio n ∧
    score fp v w / score pa v w ≤ fpRatio n := by
  have hpa : ∀ e, 0 < pa (v e) := by
    intro e
    have hp : (0 : ℝ) < (v e).product :=
      by exact_mod_cast (show 0 < (v e).product from product_pos (v e) (hv e))
    unfold pa
    positivity
  have hfp : ∀ e, 0 < fp (v e) := by
    intro e
    have hp : (0 : ℝ) < (v e).near :=
      by exact_mod_cast (show 0 < (v e).near from near_pos (v e))
    unfold fp
    positivity
  have hp := score_positive pa v w hpa hw hL
  have hf := score_positive fp v w hfp hw hL
  have hb := score_bounds n hn v hv ht w hw
  exact ⟨hp,hf,(div_le_iff₀ hf).2 hb.1,(div_le_iff₀ hp).2 hb.2.1⟩

/-- Classical concentration, with strictly positive weights on every coordinate. -/
theorem positive_concentration {E : Type*} [Fintype E] (a : E → ℝ) (j : E)
    (r : ℝ) (hr : r < a j) :
    ∃ w : E → ℝ, (∀ e, 0 < w e) ∧ (∑ e, w e) = 1 ∧ r < ∑ e, w e*a e := by
  classical
  let m : ℝ := Fintype.card E
  have hm : 0 < m := by
    have hn : Nonempty E := ⟨j⟩
    dsimp [m]
    exact_mod_cast Fintype.card_pos_iff.mpr hn
  let b : ℝ := (∑ e, a e)/m
  let d : ℝ := a j-r
  have hd : 0 < d := by dsimp [d]; linarith
  let eps : ℝ := d/(2*(|b-a j|+d+1))
  have hA : 0 ≤ |b-a j| := abs_nonneg _
  have hden : 0 < 2*(|b-a j|+d+1) := by positivity
  have heps : 0 < eps := div_pos hd hden
  have heps1 : eps < 1 := by
    apply (div_lt_one hden).2
    nlinarith
  have heq : eps * (2*(|b-a j|+d+1)) = d := by
    dsimp [eps]; exact div_mul_cancel₀ _ (ne_of_gt hden)
  have hsmall : eps * |b-a j| < d := by
    nlinarith [mul_pos heps hd, mul_nonneg heps.le hA]
  let w : E → ℝ := fun e => (if e = j then 1-eps else 0) + eps/m
  have hw : ∀ e, 0 < w e := by
    intro e
    dsimp [w]
    by_cases h : e = j <;> simp only [h, ite_true, ite_false] <;> positivity
  have hsum : (∑ e, w e) = 1 := by
    calc
      (∑ e, w e) = (1-eps) + (Fintype.card E : ℝ)*(eps/m) := by
        simp [w, Finset.sum_add_distrib]
      _ = 1 := by
        change (1-eps)+m*(eps/m) = 1
        field_simp [ne_of_gt hm]; ring
  have hvalue : (∑ e, w e*a e) = (1-eps)*a j + eps*b := by
    simp only [w, add_mul, ite_mul, zero_mul]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← Finset.mul_sum]
    dsimp [b]
    ring
  refine ⟨w, hw, hsum, ?_⟩
  rw [hvalue]
  have hab : -|b-a j| ≤ b-a j := neg_abs_le _
  have hh := mul_le_mul_of_nonneg_left hab heps.le
  dsimp [d] at hsmall
  nlinarith

/-- Strictly positive normalized edge weights approach every marked-edge gap. -/
theorem strict_gap_approach {E : Type*} [Fintype E] (a b : E → ℝ) (j : E)
    (r : ℝ) (hr : r < a j-b j) :
    ∃ w : E → ℝ, (∀ e, 0 < w e) ∧ (∑ e, w e) = 1 ∧
      r < (∑ e, w e*a e) - (∑ e, w e*b e) := by
  rcases positive_concentration (fun e => a e-b e) j r hr with ⟨w,hw,hs,hv⟩
  refine ⟨w,hw,hs,?_⟩
  simpa only [mul_sub, Finset.sum_sub_distrib] using hv

/-- The same strict-weight construction approaches every positive-denominator edge ratio. -/
theorem strict_ratio_approach {E : Type*} [Fintype E] (a b : E → ℝ)
    (hb : ∀ e, 0 < b e) (j : E) (r : ℝ) (hr : r*b j < a j) :
    ∃ w : E → ℝ, (∀ e, 0 < w e) ∧ (∑ e, w e) = 1 ∧
      r < (∑ e, w e*a e)/(∑ e, w e*b e) := by
  have hzero : (0 : ℝ) < a j-r*b j := by linarith
  rcases positive_concentration (fun e => a e-r*b e) j 0 hzero with ⟨w,hw,hs,hv⟩
  have hden : 0 < ∑ e, w e*b e :=
    Finset.sum_pos' (fun e _ => (mul_pos (hw e) (hb e)).le)
      ⟨j, Finset.mem_univ _, mul_pos (hw j) (hb j)⟩
  refine ⟨w,hw,hs,(lt_div_iff₀ hden).2 ?_⟩
  have heq : (∑ e, w e*(a e-r*b e)) =
      (∑ e, w e*a e) - r*(∑ e, w e*b e) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intros
    ring
  rw [heq] at hv
  linarith

theorem fan_facts {k : ℕ} (t : Twig) (s : Fin k → Twig) (ht : t.Valid)
    (hs : ∀ i, (s i).Valid) :
    (∀ i, (fan t s i).Valid) ∧
    (∑ i, (fan t s i).leaves) = t.leaves + ∑ i, (s i).leaves := by
  constructor
  · intro i
    cases i using Fin.cases with
    | zero => simpa [fan] using ht
    | succ i => simpa [fan] using hs i
  · rw [Fin.sum_univ_succ]
    simp [fan]

theorem branch_facts (v : View) (t : Twig) (hv : v.Valid) (ht : t.Valid) :
    (v.branch t).Valid ∧ (v.branch t).leaves + 1 = t.leaves + v.near := by
  induction v generalizing t with
  | cut => simp [View.branch, View.near, ht]
  | step k s v ih =>
    obtain ⟨hk,hs,hv⟩ := hv
    obtain ⟨ha,hb⟩ := fan_facts t s ht hs
    obtain ⟨hc,hd⟩ := ih (.join (k+1) (fan t s)) hv ⟨by omega,ha⟩
    refine ⟨hc, ?_⟩
    change (v.branch (.join (k+1) (fan t s))).leaves + 1 = (∑ i, (fan t s i).leaves) + v.near at hd
    rw [hb] at hd
    simp only [View.branch, View.near]
    omega

theorem append_facts (v w : View) (hv : v.Valid) (hw : w.Valid) :
    (v.append w).Valid ∧ (v.append w).near + 1 = v.near + w.near ∧
    (v.append w).product = v.product * w.product ∧ (v.append w).far = w.far := by
  induction v with
  | cut => simp [View.append, View.near, View.product, hw, add_comm]
  | step k s v ih =>
    obtain ⟨hk,hs,hv⟩ := hv
    obtain ⟨ha,hb,hc,hd⟩ := ih hv
    exact ⟨⟨hk,hs,ha⟩, by simp only [View.append,View.near]; omega,
      by simp only [View.append, View.product, hc, mul_assoc], hd⟩

theorem separated_coefficients {k : ℕ} (v : View) (s : Fin k → Twig) (t : Twig)
    (hv : v.Valid) (hd : 2 ≤ v.near) (hs : ∀ i, (s i).Valid) (ht : t.Valid) :
    (leftView v s t).Valid ∧ (rightView v s t).Valid ∧
    (leftView v s t).taxa = (rightView v s t).taxa ∧
    fp (leftView v s t) = fp (rightView v s t) ∧
    pa (rightView v s t) < pa (leftView v s t) ∧
    fp (leftView v s t) < pa (leftView v s t) := by
  have ht' : Twig.tip.Valid := by simp [Twig.Valid]
  obtain ⟨ha,hb⟩ := branch_facts v .tip hv ht'
  obtain ⟨hc,he⟩ := fan_facts (v.branch .tip) s ha hs
  obtain ⟨hf,hg⟩ := fan_facts .tip s ht' hs
  obtain ⟨hr,hi,hj,hm⟩ := append_facts v (.step (k+1) (fan .tip s) (.cut t)) hv
    ⟨by omega,hf,ht⟩
  have hsum : k ≤ ∑ i, (s i).leaves := by
    calc k = ∑ _i : Fin k, 1 := by simp
         _ ≤ ∑ i, (s i).leaves := Finset.sum_le_sum fun i _ => twig_leaves_pos _ (hs i)
  have hp := product_lower v hv hd
  have tip : Twig.tip.leaves = 1 := rfl
  unfold leftView rightView
  refine ⟨⟨by omega,hc,ht⟩, hr, ?_, ?_, ?_, ?_⟩
  · simp only [View.taxa, hm, View.far, View.near, he, hg, tip] at hb hi ⊢
    omega
  · simp only [fp, View.near, he, hg, tip] at hb hi ⊢
    congr 4
    omega
  · simp only [pa, hj, View.product, mul_one]
    apply one_div_lt_one_div_of_lt (by positivity)
    gcongr
    exact lt_mul_of_one_lt_left (show 0 < k+1+1 by omega) hp
  · simp only [fp, pa, View.near, View.product, he, tip] at hb ⊢
    apply one_div_lt_one_div_of_lt (by positivity)
    gcongr
    omega

theorem raise_score {E : Type*} [Fintype E] [DecidableEq E] (a : View → ℝ) (v : E → View)
    (w : E → ℝ) (j : E) (t : ℝ) :
    score a v (raiseEdge w j t) = score a v w + t * a (v j) := by
  simp [score, raiseEdge, add_mul, Finset.sum_add_distrib, ite_mul]

theorem boost (a b : ℝ) (h : 0 < b) : ∃ t : ℝ, 0 ≤ t ∧ a < t * b := by
  refine ⟨max 0 (a/b+1), le_max_left _ _, (div_lt_iff₀ h).mp ?_⟩
  exact lt_of_lt_of_le (by linarith) (le_max_right _ _)

theorem reverse_pair {E : Type*} [Fintype E] [DecidableEq E] (x y : E → View) (j l : E)
    (he : fp (x j) = fp (y j)) (hr : pa (y j) < pa (x j)) (hd : fp (x j) < pa (x j))
    (hl : fp (x l) < fp (y l)) :
    ∃ w : E → ℝ, (∀ e, 0 < w e) ∧ score pa y w < score pa x w ∧
      score fp x w < score fp y w ∧ score fp x w < score pa x w := by
  let u : E → ℝ := fun _ => 1
  obtain ⟨t,ht,ht'⟩ := boost (score fp x u - score fp y u) _ (sub_pos.mpr hl)
  let v := raiseEdge u l t
  have hfp : score fp x v < score fp y v := by
    unfold v
    rw [raise_score, raise_score]
    linarith
  obtain ⟨a,ha,ha'⟩ := boost (score pa y v - score pa x v) _ (sub_pos.mpr hr)
  obtain ⟨b,hb,hb'⟩ := boost (score fp x v - score pa x v) _ (sub_pos.mpr hd)
  refine ⟨raiseEdge v j (a+b), ?_, ?_, ?_, ?_⟩
  · intro e
    simp only [v, u, raiseEdge]
    split_ifs <;> linarith
  · simp only [raise_score _ _ v j (a+b)]
    linarith [mul_nonneg hb (sub_pos.mpr hr).le]
  · simp only [raise_score _ _ v j (a+b), he]
    linarith
  · simp only [raise_score _ _ v j (a+b)]
    linarith [mul_nonneg ha (sub_pos.mpr hd).le]

theorem common_neighbour {E : Type*} [Fintype E] [DecidableEq E] (x y : E → View)
    (i j : E) (hij : i ≠ j) (a : View → ℝ) (r : ℝ) (hr : r < 1/2)
    (hi : a (x i) = 1/2) (hj : a (y j) = 1/2)
    (hyi : a (y i) = r) (hxj : a (x j) = r)
    (ho : ∀ e, e ≠ i → e ≠ j → a (x e) = a (y e)) (w : E → ℝ) :
    score a x w - score a y w = (w i - w j) * (1/2-r) ∧
    (score a x w ≤ score a y w ↔ w i ≤ w j) := by
  have he (e : E) : w e * a (x e) - w e * a (y e) =
      (if e = i then w i * (1/2-r) else 0) - (if e = j then w j * (1/2-r) else 0) := by
    by_cases h : e = i
    · subst e
      simp [hi,hyi,hij]
      ring
    by_cases h' : e = j
    · subst e
      simp [hj,hxj,h]
      ring
    simp [h,h',ho _ h h']
  have hh : score a x w - score a y w = (w i - w j) * (1/2-r) := by
    unfold score
    rw [← Finset.sum_sub_distrib]
    simp_rw [he]
    simp [Finset.sum_sub_distrib, sub_mul]
  refine ⟨hh, ?_⟩
  rw [← sub_nonpos, hh, ← zero_mul (1/2-r), mul_le_mul_iff_left₀ (sub_pos.mpr hr), sub_nonpos]

theorem star_equal {E : Type*} [Fintype E] (x : E → View)
    (h : ∀ e, (x e).near = (x e).product) (w : E → ℝ) :
    score pa x w = score fp x w := by
  simp [score, pa, fp, h]

theorem separated_reversal {E : Type*} [Fintype E] [DecidableEq E] (x y : E → View)
    (j l : E) {k : ℕ} (v : View) (s : Fin k → Twig) (t : Twig)
    (hv : v.Valid) (hd : 2 ≤ v.near) (hs : ∀ i, (s i).Valid) (ht : t.Valid)
    (hx : x j = leftView v s t) (hy : y j = rightView v s t)
    (hxl : 2 ≤ (x l).near) (hyl : (y l).near = 1) :
    ∃ w : E → ℝ, (∀ e, 0 < w e) ∧ score pa y w < score pa x w ∧
      score fp x w < score fp y w ∧ score fp x w < score pa x w := by
  obtain ⟨_,_,_,he,hr,hp⟩ := separated_coefficients v s t hv hd hs ht
  simp only [← hx, ← hy] at he hr hp
  apply reverse_pair x y j l he hr hp
  simp only [fp, hyl]
  apply one_div_lt_one_div_of_lt (by positivity)
  gcongr
  omega

end
end Unrooted
