import CriticalCensus.Core

namespace CriticalCensus

noncomputable section

open scoped BigOperators Topology

private theorem mem_countGrid {q k : ℕ} {c : Counts q} :
    c ∈ countGrid q k ↔ ∀ i, c i ≤ k := by
  classical
  simp only [countGrid, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f, rfl⟩ i
    exact Nat.lt_succ_iff.mp (f i).isLt
  · intro h
    exact ⟨fun i => ⟨c i, by have := h i; omega⟩, rfl⟩

private theorem countSize_sub {q : ℕ} {x c : Counts q} (hx : x ≤ c) :
    countSize (c - x) = countSize c - countSize x := by
  apply Finset.sum_tsub_distrib
  exact fun i _ => hx i

private theorem repeatedMass_size {q k : ℕ} (law : Counts q → ℝ)
    (hs : ∀ c, countSize c ≠ k → law c = 0) (m : ℕ) (c : Counts q)
    (hc : countSize c ≠ m * k) : repeatedMass k law m c = 0 := by
  classical
  induction m generalizing c with
  | zero =>
      have h : c ≠ 0 := by rintro rfl; simp [countSize] at hc
      simp [repeatedMass, h]
  | succ m ih =>
      rw [repeatedMass, convolve]
      apply Finset.sum_eq_zero
      intro x _
      split_ifs with hx
      · by_cases hSize : countSize x = k
        · have hle : countSize x ≤ countSize c := Finset.sum_le_sum fun i _ => hx i
          have ht : countSize (c - x) ≠ m * k := by
            rw [countSize_sub hx, hSize]
            rw [Nat.succ_mul] at hc
            rw [hSize] at hle
            omega
          rw [ih _ ht, mul_zero]
        · rw [hs _ hSize, zero_mul]
      · rfl

private theorem censusMass_size {q : ℕ} (b : ℕ) (M : Channel q) (n : ℕ)
    (i : Fin q) (c : Counts q) (hc : countSize c ≠ b ^ n) :
    censusMass b M n i c = 0 := by
  classical
  induction n generalizing i c with
  | zero =>
      have h : c ≠ unitCount i := by
        rintro rfl
        simp [countSize, unitCount] at hc
      simp [censusMass, h]
  | succ n ih =>
      rw [censusMass]
      apply repeatedMass_size
      · intro x hx
        simp [ih _ _ hx]
      · simpa only [pow_succ'] using hc

private theorem absorbingCounts_size (k : ℕ) : countSize (absorbingCounts k) = k := by
  simp [countSize, absorbingCounts]

private theorem absorbingCounts_bound {k l : ℕ} (h : k ≤ l) :
    absorbingCounts k ≤ absorbingCounts l := by
  intro i
  by_cases hi : i = 1 <;> simp [absorbingCounts, hi, h]

private theorem absorbingCounts_sub (k l : ℕ) :
    absorbingCounts k - absorbingCounts l = absorbingCounts (k - l) := by
  funext i
  by_cases hi : i = 1 <;> simp [absorbingCounts, hi]

private theorem only_absorbing_term {x : Counts 2} {k l : ℕ}
    (hx : x ≤ absorbingCounts l) (hs : countSize x = k) : x = absorbingCounts k := by
  have h0 := hx (0 : Fin 2)
  have hz : x 0 = 0 := by simpa [absorbingCounts] using h0
  have h1 : x 1 = k := by simpa [countSize, Fin.sum_univ_two, hz] using hs
  funext i
  fin_cases i <;> simp [absorbingCounts, hz, h1]

private theorem repeatedMass_absorbing {k : ℕ} (law : Counts 2 → ℝ)
    (hs : ∀ c, countSize c ≠ k → law c = 0) (m : ℕ) :
    repeatedMass k law m (absorbingCounts (m * k)) = (law (absorbingCounts k)) ^ m := by
  classical
  induction m with
  | zero =>
      have hz : absorbingCounts 0 = 0 := by funext i; simp [absorbingCounts]
      simp [repeatedMass, hz]
  | succ m ih =>
      rw [repeatedMass, convolve]
      rw [Finset.sum_eq_single (absorbingCounts k)]
      · have hle : k ≤ (m + 1) * k := by rw [Nat.succ_mul]; omega
        rw [ite_eq_left (absorbingCounts_bound hle), absorbingCounts_sub]
        rw [show (m + 1) * k - k = m * k by simp [Nat.succ_mul]]
        rw [ih, pow_succ']
      · intro x _ hne
        split_ifs with hx
        · rw [hs _ (fun he => hne (only_absorbing_term hx he)), zero_mul]
        · rfl
      · intro h
        exact (h (mem_countGrid.mpr fun i => by simp [absorbingCounts]; split <;> omega)).elim

private theorem erasure_zero_step (p : ℝ) (f : Fin 2 → ℝ) :
    (∑ i, erasure p 0 i * f i) = p * f 0 + (1 - p) * f 1 := by
  simp [Fin.sum_univ_two, erasure]

private theorem erasure_one_step (p : ℝ) (f : Fin 2 → ℝ) :
    (∑ i, erasure p 1 i * f i) = f 1 := by
  simp [Fin.sum_univ_two, erasure]

/-- The pure absorbing census has the extinction-iterate mass for the transient root
and unit mass for the absorbing root. -/
theorem erasure_extinction_masses (b n : ℕ) (p : ℝ) :
    (censusMass b (erasure p) n 0 (absorbingCounts (b ^ n)) = extinctionIterate b p n) ∧
    (censusMass b (erasure p) n 1 (absorbingCounts (b ^ n)) = 1) := by
  induction n with
  | zero =>
      have h₁ : absorbingCounts 1 = unitCount 1 := rfl
      have h₀ : unitCount (1 : Fin 2) ≠ unitCount 0 := by
        intro h
        have he := congrFun h (0 : Fin 2)
        simp [unitCount] at he
      simp [censusMass, extinctionIterate, h₀, h₁]
  | succ n ih =>
      constructor
      · rw [censusMass, pow_succ', repeatedMass_absorbing, erasure_zero_step, ih.1, ih.2]
        · simp [extinctionIterate, add_comm]
        · intro c hc
          simp [censusMass_size b _ n _ _ hc]
      · rw [censusMass, pow_succ', repeatedMass_absorbing, erasure_one_step, ih.2, one_pow]
        intro c hc
        simp [censusMass_size b _ n _ _ hc]

private theorem countSize_le_of_coordinate {q : ℕ} (c : Counts q) (i : Fin q) :
    c i ≤ countSize c :=
  Finset.single_le_sum (fun j _ => Nat.zero_le (c j)) (Finset.mem_univ i)

private theorem convolve_sum {q k l : ℕ} (left right : Counts q → ℝ)
    (hr : ∀ c, countSize c ≠ l → right c = 0) :
    (∑ c ∈ countGrid q (k + l), convolve k left right c) =
    (∑ x ∈ countGrid q k, left x) * (∑ y ∈ countGrid q l, right y) := by
  classical
  simp only [convolve]
  rw [Finset.sum_comm, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.mul_sum]
  let domain := (countGrid q (k + l)).filter fun c => x ≤ c ∧ c - x ∈ countGrid q l
  calc
    _ = ∑ c ∈ domain, if x ≤ c then left x * right (c - x) else 0 := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro c hc hn
      by_cases hxc : x ≤ c
      · simp only [Finset.mem_filter, hc, hxc, true_and] at hn
        rw [ite_eq_left hxc, hr, mul_zero]
        intro hs
        exact hn (mem_countGrid.mpr fun i => hs ▸ countSize_le_of_coordinate (c - x) i)
      · simp [hxc]
    _ = ∑ y ∈ countGrid q l, left x * right y := by
      refine Finset.sum_bij' (fun c _ => c - x) (fun y _ => x + y) ?_ ?_ ?_ ?_ ?_
      · intro c hc
        exact (Finset.mem_filter.mp hc).2.2
      · intro y hy
        apply Finset.mem_filter.mpr
        refine ⟨mem_countGrid.mpr (fun i => Nat.add_le_add (mem_countGrid.mp hx i)
          (mem_countGrid.mp hy i)), ?_, ?_⟩
        · intro i
          exact Nat.le_add_right _ _
        · simpa only [add_tsub_cancel_left] using hy
      · intro c hc
        funext i
        exact Nat.add_sub_of_le ((Finset.mem_filter.mp hc).2.1 i)
      · intro y _
        exact add_tsub_cancel_left x y
      · intro c hc
        exact ite_eq_left (Finset.mem_filter.mp hc).2.1

private theorem repeatedMass_sum {q k : ℕ} (law : Counts q → ℝ)
    (hs : ∀ c, countSize c ≠ k → law c = 0) (m : ℕ) :
    (∑ c ∈ countGrid q (m * k), repeatedMass k law m c) =
      (∑ c ∈ countGrid q k, law c) ^ m := by
  classical
  induction m with
  | zero =>
      simp only [Nat.zero_mul, repeatedMass, pow_zero]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro c _ hc
        simp [hc]
      · intro hc
        exact (hc (mem_countGrid.mpr (fun _ => Nat.zero_le _))).elim
  | succ m ih =>
      simp only [repeatedMass, Nat.succ_mul, add_comm (m * k) k]
      rw [convolve_sum _ _ (repeatedMass_size law hs m), ih, pow_succ']

private theorem repeatedMass_nonneg {q k : ℕ} (law : Counts q → ℝ)
    (hn : ∀ c, 0 ≤ law c) (m : ℕ) (c : Counts q) : 0 ≤ repeatedMass k law m c := by
  classical
  induction m generalizing c with
  | zero => simp [repeatedMass]; split <;> norm_num
  | succ m ih =>
      rw [repeatedMass, convolve]
      apply Finset.sum_nonneg
      intro x _
      split_ifs
      · exact mul_nonneg (hn x) (ih _)
      · exact le_rfl

/-- The finite count recursion gives nonnegative masses. -/
theorem censusMass_nonneg {q : ℕ} (b : ℕ) (M : Channel q)
    (hM : rowStochastic M) (n : ℕ) (i : Fin q) (c : Counts q) :
    0 ≤ censusMass b M n i c := by
  classical
  induction n generalizing i c with
  | zero => simp [censusMass]; split <;> norm_num
  | succ n ih =>
      rw [censusMass]
      exact repeatedMass_nonneg _ (fun x =>
        Finset.sum_nonneg fun j _ => mul_nonneg (hM.1 i j) (ih j x)) _ _

/-- The finite count recursion preserves mass for every row-stochastic channel. -/
theorem censusMass_sum {q : ℕ} (b : ℕ) (M : Channel q)
    (hM : rowStochastic M) (n : ℕ) (i : Fin q) :
    (∑ c ∈ countGrid q (b ^ n), censusMass b M n i c) = 1 := by
  classical
  induction n generalizing i with
  | zero =>
      simp only [pow_zero, censusMass]
      rw [Finset.sum_eq_single (unitCount i)]
      · simp
      · intro c _ hc
        simp [hc]
      · intro hc
        exact (hc (mem_countGrid.mpr (fun j => by by_cases hj : j = i <;> simp [unitCount, hj]))).elim
  | succ n ih =>
      simp only [censusMass, pow_succ']
      rw [repeatedMass_sum]
      · rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, ih, mul_one, hM.2 i, one_pow]
      · intro c hc
        simp [censusMass_size b M n _ _ hc]

private theorem erasure_stochastic {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) :
    rowStochastic (erasure p) := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [erasure, hp, sub_nonneg.mpr hp₁]
  · intro i
    fin_cases i <;> simp [Fin.sum_univ_two, erasure]

/-- Census total variation against an absorbing root is the transient process survival
probability. -/
theorem erasure_tv (b n : ℕ) (p : ℝ) (_hb : 2 ≤ b) (hp : 0 ≤ p) (hp₁ : p ≤ 1) :
    censusTV b (erasure p) n 0 1 = 1 - extinctionIterate b p n := by
  classical
  let grid := countGrid 2 (b ^ n)
  let absorbing := absorbingCounts (b ^ n)
  have hmem : absorbing ∈ grid := mem_countGrid.mpr fun i => by
    simp [absorbing, absorbingCounts]
    split <;> omega
  have hM := erasure_stochastic hp hp₁
  let first := censusMass b (erasure p) n 0
  let second := censusMass b (erasure p) n 1
  have hFirst : first absorbing = extinctionIterate b p n := (erasure_extinction_masses b n p).1
  have hSecond : second absorbing = 1 := (erasure_extinction_masses b n p).2
  have hFirstNonneg : ∀ c, 0 ≤ first c := censusMass_nonneg b _ hM n 0
  have hSecondNonneg : ∀ c, 0 ≤ second c := censusMass_nonneg b _ hM n 1
  have hFirstSum : (∑ c ∈ grid, first c) = 1 := censusMass_sum b _ hM n 0
  have hSecondSum : (∑ c ∈ grid, second c) = 1 := censusMass_sum b _ hM n 1
  have hFirstErase : (∑ c ∈ grid.erase absorbing, first c) + first absorbing = 1 :=
    (Finset.sum_erase_add grid first hmem).trans hFirstSum
  have hSecondErase : (∑ c ∈ grid.erase absorbing, second c) = 0 := by
    have h := (Finset.sum_erase_add grid second hmem).trans hSecondSum
    rw [hSecond] at h
    linarith
  have hSecondOff : ∀ c ∈ grid.erase absorbing, second c = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun c _ => hSecondNonneg c).mp hSecondErase
  have hFirstBound : first absorbing ≤ 1 := hFirstSum ▸ Finset.single_le_sum
    (fun c _ => hFirstNonneg c) hmem
  change (∑ c ∈ grid, |first c - second c|) / 2 = _
  rw [← Finset.sum_erase_add grid (fun c => |first c - second c|) hmem]
  have hOff : (∑ c ∈ grid.erase absorbing, |first c - second c|) =
      ∑ c ∈ grid.erase absorbing, first c := by
    apply Finset.sum_congr rfl
    intro c hc
    simp [hSecondOff c hc, abs_of_nonneg (hFirstNonneg c)]
  rw [hOff, hSecond, abs_of_nonpos (sub_nonpos.mpr hFirstBound), ← hFirst]
  linarith

private theorem extinction_nonneg (b : ℕ) (p : ℝ) (hp : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ) :
    0 ≤ extinctionIterate b p n := by
  induction n with
  | zero => simp [extinctionIterate]
  | succ n ih =>
      rw [extinctionIterate]
      exact pow_nonneg (add_nonneg (sub_nonneg.mpr hp₁) (mul_nonneg hp ih)) _

/-- A supercritical transient process preserves a positive census distance at every depth. -/
theorem erasure_survives (b : ℕ) (p : ℝ) (hb : 2 ≤ b) (hp : 0 < p) (hp₁ : p < 1)
    (hSuper : 1 < (b : ℝ) * p) :
    ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ censusTV b (erasure p) n 0 1 := by
  let f (s : ℝ) := (1 - p + p * s) ^ b
  have hInner : HasDerivAt (fun s : ℝ => 1 - p + p * s) p 1 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).const_mul p).const_add (1 - p)
  have hDer : HasDerivAt f ((b : ℝ) * p) 1 := by
    convert hInner.pow b using 1
    have h : 1 - p + p * (1 : ℝ) = 1 := by ring
    rw [h, one_pow, mul_one]
  have ht := hDer.tendsto_slope.mono_left (nhdsLT_le_nhdsNE (1 : ℝ))
  have hx : ∀ᶠ s in 𝓝[<] (1 : ℝ), 1 < slope f 1 s := ht.eventually (Ioi_mem_nhds hSuper)
  have hy : ∀ᶠ s in 𝓝[<] (1 : ℝ), 0 < s :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have hz : ∀ᶠ s in 𝓝[<] (1 : ℝ), s < 1 := self_mem_nhdsWithin
  obtain ⟨s, hslope, hs0, hs1⟩ := (hx.and (hy.and hz)).exists
  have hf1 : f 1 = 1 := by simp [f]
  have hfs : f s < s := by
    rw [slope_def_field, hf1] at hslope
    have he := (lt_div_iff_of_neg (sub_neg.mpr hs1)).mp hslope
    linarith
  have hBound (n : ℕ) : extinctionIterate b p n ≤ s := by
    induction n with
    | zero => simpa [extinctionIterate] using hs0.le
    | succ n ih =>
        have h0 := extinction_nonneg b p hp.le hp₁.le n
        have hNext : extinctionIterate b p (n + 1) ≤ f s := by
          unfold f
          rw [extinctionIterate]
          gcongr
        exact hNext.trans hfs.le
  refine ⟨1 - s, by linarith, fun n => ?_⟩
  rw [erasure_tv b n p hb hp.le hp₁.le]
  linarith [hBound n]

/-- At branching four and retention one half the extinction probability is at most one quarter. -/
theorem critical_extinction_bound (n : ℕ) : extinctionIterate 4 (1 / 2) n ≤ 1 / 4 := by
  induction n with
  | zero => norm_num [extinctionIterate]
  | succ n ih =>
      rw [extinctionIterate]
      have h₀ : 0 ≤ extinctionIterate 4 (1 / 2) n := by
        cases n with
        | zero => simp [extinctionIterate]
        | succ n =>
            rw [extinctionIterate]
            positivity
      calc
        (1 - 1 / 2 + 1 / 2 * extinctionIterate 4 (1 / 2) n) ^ 4 ≤
            (5 / 8 : ℝ) ^ 4 := by
          gcongr
          linarith
        _ ≤ 1 / 4 := by norm_num

/-- The exact census distinguishes the roots at every depth in the critical reducible example. -/
theorem critical_erasure_tv_bound (n : ℕ) :
    (3 / 4 : ℝ) ≤ censusTV 4 (erasure (1 / 2)) n 0 1 := by
  rw [erasure_tv 4 n (1 / 2) (by norm_num) (by norm_num) (by norm_num)]
  linarith [critical_extinction_bound n]


/-- The critical retention gives persistent census distance on every regular branching factor. -/
theorem critical_erasure_survives (b : ℕ) (hb : 2 ≤ b) :
    let p := (Real.sqrt (b : ℝ))⁻¹
    (b : ℝ) * p ^ 2 = 1 ∧ ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ censusTV b (erasure p) n 0 1 := by
  dsimp
  have hb₁ : 1 < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  have hb₀ : 0 ≤ (b : ℝ) := Nat.cast_nonneg b
  have hr : 1 < Real.sqrt (b : ℝ) := (Real.lt_sqrt (by norm_num)).mpr (by simpa using hb₁)
  have hr₀ : 0 < Real.sqrt (b : ℝ) := lt_trans zero_lt_one hr
  have hsq : Real.sqrt (b : ℝ) ^ 2 = b := Real.sq_sqrt hb₀
  constructor
  · rw [inv_pow, hsq, mul_inv_cancel₀ (by positivity)]
  · apply erasure_survives b _ hb (inv_pos.mpr hr₀) (inv_lt_one_of_one_lt₀ hr)
    rw [← div_eq_mul_inv, lt_div_iff₀ hr₀, one_mul]
    calc
      _ < Real.sqrt (b : ℝ) ^ 2 := by nlinarith [mul_pos hr₀ (sub_pos.mpr hr)]
      _ = _ := hsq


/-- The transient census distance converges to a positive survival probability. -/
theorem erasure_tv_positive_limit (b : ℕ) (p : ℝ) (hb : 2 ≤ b)
    (hp : 0 < p) (hp₁ : p < 1) (hSuper : 1 < (b : ℝ) * p) :
    ∃ d : ℝ, 0 < d ∧ Filter.Tendsto (fun n => censusTV b (erasure p) n 0 1)
      Filter.atTop (𝓝 d) := by
  have hStep (n : ℕ) : extinctionIterate b p n ≤ extinctionIterate b p (n + 1) := by
    induction n with
    | zero => simpa only [extinctionIterate] using extinction_nonneg b p hp.le hp₁.le 1
    | succ n ih =>
        change (1 - p + p * extinctionIterate b p n) ^ b ≤
          (1 - p + p * extinctionIterate b p (n + 1)) ^ b
        have h0 := extinction_nonneg b p hp.le hp₁.le n
        gcongr
  let tv (n : ℕ) := censusTV b (erasure p) n 0 1
  have hAnti : Antitone tv := by
    apply antitone_nat_of_succ_le
    intro n
    change censusTV b (erasure p) (n + 1) 0 1 ≤ censusTV b (erasure p) n 0 1
    rw [erasure_tv b (n + 1) p hb hp.le hp₁.le, erasure_tv b n p hb hp.le hp₁.le]
    linarith [hStep n]
  obtain ⟨c, hc, hLower⟩ := erasure_survives b p hb hp hp₁ hSuper
  have hBdd : BddBelow (Set.range tv) := ⟨c, by
    rintro _ ⟨n, rfl⟩
    exact hLower n⟩
  have hLimit := tendsto_atTop_ciInf hAnti hBdd
  refine ⟨⨅ n, tv n, hc.trans_le ?_, hLimit⟩
  exact ge_of_tendsto hLimit (Filter.Eventually.of_forall hLower)


end
end CriticalCensus
