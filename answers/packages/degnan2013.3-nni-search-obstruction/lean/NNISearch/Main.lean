import NNISearch.Defs

namespace NNISearch

open scoped BigOperators

theorem witness_incompatibility :
    ∀ i : Fin 8, ∀ b : Bool, b ∈ destroyed i →
      ¬ Compatible (marker b) (witness i) := by
  intro i b
  fin_cases i <;> cases b <;> unfold Compatible <;> decide

theorem compatible_image_iff (f : ℕ → ℕ) (hf : Function.Injective f)
    (a b : Finset ℕ) :
    Compatible (a.image f) (b.image f) ↔ Compatible a b := by
  simp only [Compatible, Finset.image_subset_image_iff hf, Finset.disjoint_image hf]

theorem witnessed_marker_absent (f : ℕ → ℕ) (hf : Function.Injective f)
    (family : Finset (Finset ℕ)) (hfamily : CompatibleFamily family)
    (i : Fin 8) (hw : (witness i).image f ∈ family)
    (b : Bool) (hb : b ∈ destroyed i) : (marker b).image f ∉ family := by
  intro hm
  exact witness_incompatibility i b hb
    ((compatible_image_iff f hf _ _).mp (hfamily _ hm _ hw))

theorem missing_one_step {α : Type*} [DecidableEq α]
    (m a b : Finset α) (h : OneReplace a b) : missing m b ≤ missing m a + 1 := by
  rcases h with ⟨old, new, rfl⟩
  have hs : m \ insert new (a.erase old) ⊆ (m \ a) ∪ {old} := by
    intro x hx
    rcases Finset.mem_sdiff.mp hx with ⟨hxm, hxn⟩
    by_cases hxa : x ∈ a
    · have heq : x = old := by
        by_contra hne
        exact hxn (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hxa⟩))
      simp [heq]
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxm, hxa⟩)
  calc
    missing m (insert new (a.erase old)) ≤ ((m \ a) ∪ {old}).card :=
      Finset.card_le_card hs
    _ ≤ (m \ a).card + ({old} : Finset α).card := Finset.card_union_le _ _
    _ = missing m a + 1 := by simp [missing]

theorem missing_path_bound {α : Type*} [DecidableEq α]
    {k : ℕ} {a b : Finset α} (h : EditPath k a b) (m : Finset α) :
    missing m b ≤ missing m a + k := by
  induction h with
  | nil a => simp
  | @snoc k a b c hp hs ih =>
      have hstep := missing_one_step m b c hs
      omega

theorem marker_path_bound {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (mark : ι → α) (hinj : Function.Injective mark) (lost : Finset ι)
    {k : ℕ} {a b : Finset α} (hp : EditPath k a b)
    (hin : ∀ i ∈ lost, mark i ∈ a) (hout : ∀ i ∈ lost, mark i ∉ b) :
    lost.card ≤ k := by
  have hs : lost.image mark ⊆ a \ b := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    exact Finset.mem_sdiff.mpr ⟨hin i hi, hout i hi⟩
  have hc : lost.card ≤ missing a b := by
    rw [← Finset.card_image_of_injective lost hinj]
    exact Finset.card_le_card hs
  have hp' := missing_path_bound hp a
  simp only [missing, Finset.sdiff_self, Finset.card_empty, zero_add] at hp'
  exact hc.trans hp'

theorem block_valid {x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    (block x y).Valid := by
  have hx2 : x ^ 2 ≤ 1 := by nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
  have hy2 : y ^ 2 ≤ 1 := by nlinarith [mul_nonneg hy.1 (sub_nonneg.mpr hy.2)]
  have hys : 0 ≤ 1 - y ^ 2 := sub_nonneg.mpr hy2
  have hq₁ : 0 ≤ 2 * x ^ 2 * (1 - y) ^ 2 / 9 := by positivity
  have hq₂ : 0 ≤ 2 * x ^ 2 * (1 - y ^ 2) / 3 := by positivity
  have hprod0 : 0 ≤ (1 - y) * (y + 2) :=
    mul_nonneg (sub_nonneg.mpr hy.2) (by linarith [hy.1])
  have hprod2 : (1 - y) * (y + 2) ≤ 2 := by nlinarith [sq_nonneg y]
  have hsum : 2 * x ^ 2 * (1 - y) ^ 2 / 9 +
      2 * x ^ 2 * (1 - y ^ 2) / 3 ≤ 8 / 9 := by
    calc
      _ = (4 / 9 : ℝ) * x ^ 2 * ((1 - y) * (y + 2)) := by ring
      _ ≤ (4 / 9 : ℝ) * 1 * 2 := by gcongr <;> assumption
      _ = 8 / 9 := by norm_num
  dsimp [Block.Valid, block]
  exact ⟨by linarith, hq₁, hq₂, by ring⟩

theorem block_first_event_identity (x y : ℝ) :
    (block x y).one = 4 * (x ^ 2 * (1 - y) ^ 2 / 18) ∧
    (block x y).two = 4 * (x ^ 2 * (1 - y ^ 2) / 6) := by
  constructor <;> dsimp [block] <;> ring

theorem pgf_append (a b : Law) (z : ℝ) :
    pgf (a ++ b) z = pgf a z + pgf b z := by
  induction a with
  | nil => simp [pgf]
  | cons a as ih => rcases a with ⟨j, w⟩; simp [pgf, ih, add_assoc]

theorem pgf_push (a : ℕ) (w z : ℝ) (p : Law) :
    pgf (push a w p) z = w * z ^ a * pgf p z := by
  induction p with
  | nil => simp [push, pgf]
  | cons b bs ih =>
      rcases b with ⟨j, v⟩
      simp only [push, List.map_cons, pgf, pow_add] at ih ⊢
      rw [ih]
      ring

theorem distribution_pgf (bs : List Block) (z : ℝ) :
    pgf (distribution bs) z = productFactor bs z := by
  induction bs with
  | nil => simp [distribution, pgf, productFactor]
  | cons b bs ih =>
      simp only [distribution, pgf_append, pgf_push, ih, pow_zero, pow_one,
        productFactor, List.map_cons, List.prod_cons]
      dsimp [factor]
      ring

theorem massAt_append (a b : Law) (k : ℕ) :
    massAt (a ++ b) k = massAt a k + massAt b k := by
  induction a with
  | nil => simp [massAt]
  | cons a as ih => rcases a with ⟨j, w⟩; simp [massAt, ih, add_assoc]

theorem massAt_push (a k : ℕ) (w : ℝ) (p : Law) :
    massAt (push a w p) k = if a ≤ k then w * massAt p (k - a) else 0 := by
  induction p with
  | nil => simp [push, massAt]
  | cons b bs ih =>
      rcases b with ⟨j, v⟩
      simp only [push, List.map_cons, massAt] at ih ⊢
      rw [ih]
      by_cases ha : a ≤ k
      · have he : j + a = k ↔ j = k - a := by omega
        simp only [if_pos ha, he]
        split_ifs <;> ring
      · have he : j + a ≠ k := by omega
        simp [ha, he]

theorem coefficient_correct (bs : List Block) (k : ℕ) :
    coefficient bs k = massAt (distribution bs) k := by
  induction bs generalizing k with
  | nil => simp [coefficient, distribution, massAt, eq_comm]
  | cons b bs ih =>
      rcases k with _ | k
      · simp [coefficient, distribution, massAt_append, massAt_push, ih]
      · rcases k with _ | k
        · simp [coefficient, distribution, massAt_append, massAt_push, ih]
        · have h1 : k + 2 - 1 = k + 1 := by omega
          have h2 : k + 2 - 2 = k := by omega
          have hle1 : 1 ≤ k + 2 := by omega
          have hle2 : 2 ≤ k + 2 := by omega
          simp [coefficient, distribution, massAt_append, massAt_push, ih,
            h1, h2, hle1, hle2, add_assoc]

theorem cdf_zero (p : Law) : cdf p 0 = massAt p 0 := by
  induction p with
  | nil => rfl
  | cons a as ih => rcases a with ⟨j, w⟩; simp [cdf, massAt, ih]

theorem cdf_succ (p : Law) (k : ℕ) :
    cdf p (k + 1) = cdf p k + massAt p (k + 1) := by
  induction p with
  | nil => simp [cdf, massAt]
  | cons a as ih =>
      rcases a with ⟨j, w⟩
      by_cases h0 : j ≤ k
      · have h1 : j ≤ k + 1 := by omega
        have h2 : j ≠ k + 1 := by omega
        simp [cdf, massAt, ih, h0, h1, h2, add_assoc]
      · by_cases h1 : j = k + 1
        · subst j
          simp [cdf, massAt, ih] <;> ring
        · have h2 : ¬j ≤ k + 1 := by omega
          simp [cdf, massAt, ih, h0, h1, h2]

theorem cdf_coefficients (bs : List Block) (k : ℕ) :
    cdf (distribution bs) k = ∑ j ∈ Finset.range (k + 1), coefficient bs j := by
  induction k with
  | zero => simp [cdf_zero, coefficient_correct]
  | succ k ih =>
      rw [cdf_succ, ih, ← coefficient_correct bs (k + 1),
        Finset.sum_range_succ (coefficient bs) (k + 1)]

theorem push_nonnegative {p : Law} (hp : Nonnegative p) (a : ℕ)
    {w : ℝ} (hw : 0 ≤ w) : Nonnegative (push a w p) := by
  intro b hb
  rcases List.mem_map.mp hb with ⟨c, hc, rfl⟩
  exact mul_nonneg hw (hp c hc)

theorem distribution_nonnegative (bs : List Block)
    (h : ∀ b ∈ bs, b.Valid) : Nonnegative (distribution bs) := by
  induction bs with
  | nil => simp [Nonnegative, distribution]
  | cons b bs ih =>
      have hb := h b (by simp)
      have ht := ih (fun c hc => h c (by simp [hc]))
      intro a ha
      simp only [distribution, List.mem_append, or_assoc] at ha
      rcases ha with ha | ha | ha
      · exact push_nonnegative ht 0 hb.1 a ha
      · exact push_nonnegative ht 1 hb.2.1 a ha
      · exact push_nonnegative ht 2 hb.2.2.1 a ha

theorem distribution_normalized (bs : List Block)
    (h : ∀ b ∈ bs, b.Valid) : pgf (distribution bs) 1 = 1 := by
  rw [distribution_pgf]
  induction bs with
  | nil => simp [productFactor]
  | cons b bs ih =>
      have hb := (h b (by simp)).2.2.2
      have ht := ih (fun c hc => h c (by simp [hc]))
      simpa [productFactor, factor, hb] using ht

theorem cdf_nonnegative (p : Law) (hp : Nonnegative p) (k : ℕ) : 0 ≤ cdf p k := by
  induction p with
  | nil => simp [cdf]
  | cons a as ih =>
      rcases a with ⟨j, w⟩
      have hw := hp (j, w) (by simp)
      have ht := ih (fun b hb => hp b (by simp [hb]))
      dsimp [cdf]
      split_ifs <;> linarith

theorem cdf_pgf_bound (p : Law) (hp : Nonnegative p) (k : ℕ)
    {z : ℝ} (hz : 0 < z ∧ z ≤ 1) : z ^ k * cdf p k ≤ pgf p z := by
  induction p with
  | nil => simp [cdf, pgf]
  | cons a as ih =>
      rcases a with ⟨j, w⟩
      have hw := hp (j, w) (by simp)
      have ht := ih (fun b hb => hp b (by simp [hb]))
      by_cases hj : j ≤ k
      · have hpow := pow_le_pow_of_le_one hz.1.le hz.2 hj
        have hmul := mul_le_mul_of_nonneg_left hpow hw
        simp only [cdf, pgf, if_pos hj]
        nlinarith
      · have hterm : 0 ≤ w * z ^ j := mul_nonneg hw (pow_nonneg hz.1.le _)
        simp only [cdf, pgf, if_neg hj, zero_add]
        linarith

theorem half_tail_bound (bs : List Block) (h : ∀ b ∈ bs, b.Valid) (k : ℕ) :
    cdf (distribution bs) k ≤ 2 ^ k * productFactor bs (1 / 2) := by
  have hc := cdf_pgf_bound (distribution bs) (distribution_nonnegative bs h)
    k (z := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [distribution_pgf] at hc
  calc
    cdf (distribution bs) k =
        (2 ^ k * (1 / 2 : ℝ) ^ k) * cdf (distribution bs) k := by
      rw [← mul_pow]
      norm_num
    _ = 2 ^ k * ((1 / 2 : ℝ) ^ k * cdf (distribution bs) k) := by ring
    _ ≤ 2 ^ k * productFactor bs (1 / 2) :=
      mul_le_mul_of_nonneg_left hc (by positivity)

theorem explicit_constants :
    factor explicitBlock (1 / 2) = 780665332223 / 2000000000000 ∧
    beta = 475767400508642888542421866752173567 /
      500000000000000000000000000000000000 ∧ 0 < beta ∧ beta < 1 := by
  norm_num [beta, explicitBlock, block, factor]

theorem linear_radius_bound (r : ℕ) :
    cdf (distribution (List.replicate (3 * r) explicitBlock)) (4 * r) ≤ beta ^ r := by
  have hv : ∀ b ∈ List.replicate (3 * r) explicitBlock, b.Valid := by
    intro b hb
    have he : b = explicitBlock := (List.mem_replicate.mp hb).2
    subst b
    exact block_valid ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hc := half_tail_bound (List.replicate (3 * r) explicitBlock) hv (4 * r)
  have he : (2 : ℝ) ^ (4 * r) *
      productFactor (List.replicate (3 * r) explicitBlock) (1 / 2) = beta ^ r := by
    simp only [productFactor, List.map_replicate, List.prod_replicate, pow_mul]
    norm_num only [show (2 : ℝ) ^ 4 = 16 by norm_num]
    rw [beta, mul_pow]
  simpa only [he] using hc

theorem finite_union_bound {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (w : Ω → ℝ) (hw : ∀ a, 0 ≤ w a) (event : ι → Ω → Prop)
    [DecidablePred (fun a => ∃ i, event i a)] [∀ i, DecidablePred (event i)]
    (c : ℝ) (hc : ∀ i, (∑ a, if event i a then w a else 0) ≤ c) :
    (∑ a, if ∃ i, event i a then w a else 0) ≤ Fintype.card ι * c := by
  classical
  have hp (a : Ω) : (if ∃ i, event i a then w a else 0) ≤
      ∑ i, if event i a then w a else 0 := by
    split_ifs with h
    · obtain ⟨i, hi⟩ := h
      have hn : ∀ j ∈ (Finset.univ : Finset ι),
          0 ≤ (if event j a then w a else 0) := by
        intro j _
        split_ifs <;> simp [hw a]
      simpa only [if_pos hi] using (Finset.single_le_sum hn (Finset.mem_univ i))
    · exact Finset.sum_nonneg (fun j _ => by split_ifs <;> simp [hw a])
  calc
    _ ≤ ∑ a, ∑ i, if event i a then w a else 0 := Finset.sum_le_sum (fun a _ => hp a)
    _ = ∑ i, ∑ a, if event i a then w a else 0 := Finset.sum_comm
    _ ≤ ∑ _i : ι, c := Finset.sum_le_sum (fun i _ => hc i)
    _ = Fintype.card ι * c := by simp

theorem lower_score_bound {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (hw : ∀ a, 0 ≤ w a) (lower distance : Ω → ℕ)
    (h : ∀ a, lower a ≤ distance a) (k : ℕ) :
    (∑ a, if distance a ≤ k then w a else 0) ≤
      ∑ a, if lower a ≤ k then w a else 0 := by
  apply Finset.sum_le_sum
  intro a _
  by_cases hd : distance a ≤ k
  · have hl := (h a).trans hd
    simp [hd, hl]
  · simp only [if_neg hd]
    split_ifs <;> simp [hw a]

/-- An elementary finite-probability version of the coupling margin step used
in the separate process extension. -/
theorem mode_persists (p q g ε : ℝ)
    (hgap : g ≤ p - q) (hε : 0 ≤ ε) (hsmall : 4 * ε ≤ g)
    (p' q' : ℝ) (hp : |p' - p| ≤ ε) (hq : |q' - q| ≤ ε) :
    g / 2 ≤ p' - q' := by
  rcases abs_le.mp hp with ⟨hp0, hp1⟩
  rcases abs_le.mp hq with ⟨hq0, hq1⟩
  linarith

end NNISearch
