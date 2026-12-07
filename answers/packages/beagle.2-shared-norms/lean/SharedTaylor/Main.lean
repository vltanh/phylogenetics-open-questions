module

public import SharedTaylor.Model

@[expose] public section

namespace SharedTaylor

private noncomputable def absoluteKernel {n : ℕ} (A : Kernel n) : Kernel n :=
  fun i j => |A i j|

private noncomputable def dot {n : ℕ} (u v : Column n) : ℝ :=
  ∑ i, u i * v i

private theorem dot_apply {n : ℕ} (A : Kernel n) (v w : Column n) :
    dot w (applyKernel (absoluteKernel A) v) = dot (applyKernel (absTranspose A) w) v := by
  simp only [dot, applyKernel, absoluteKernel, absTranspose, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem prefix_shift {n : ℕ} (A : Kernel n) (v : Column n) (q : ℕ) :
    applyPrefix A (applyKernel A v) q = applyPrefix A v (q + 1) := by
  induction q with
  | zero => rfl
  | succ q ih => simp only [applyPrefix, ih]

private theorem dot_prefix {n : ℕ} (A : Kernel n) (q : ℕ) (v w : Column n) :
    dot w (applyPrefix (absoluteKernel A) v q) =
      dot (applyPrefix (absTranspose A) w q) v := by
  induction q generalizing w with
  | zero => rfl
  | succ q ih =>
    rw [show applyPrefix (absoluteKernel A) v (q + 1) =
      applyKernel (absoluteKernel A) (applyPrefix (absoluteKernel A) v q) by rfl,
      dot_apply, ih, prefix_shift]

private theorem absolute_sum {n : ℕ} (A : Kernel n) (q : ℕ) (j : Fin (n + 1)) :
    (∑ i, applyPrefix (absoluteKernel A) (basis j) q i) = envelope A q j := by
  simpa [dot, basis, envelope] using dot_prefix A q (basis j) (fun _ => 1)

private theorem prefix_majorant {n : ℕ} (A : Kernel n) (q : ℕ) (i j : Fin (n + 1)) :
    |applyPrefix A (basis j) q i| ≤ applyPrefix (absoluteKernel A) (basis j) q i := by
  induction q generalizing i with
  | zero => by_cases h : i = j <;> simp [applyPrefix, basis, h]
  | succ q ih =>
    simp only [applyPrefix, applyKernel, absoluteKernel]
    calc
      _ ≤ ∑ k, |A i k * applyPrefix A (basis j) q k| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := Finset.sum_le_sum fun k _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (ih k) (abs_nonneg _)

/-- The absolute-transpose prefix bounds every signed column norm. -/
theorem column_majorant {n : ℕ} (A : Kernel n) (q : ℕ) (j : Fin (n + 1)) :
    columnNorm A q j ≤ envelope A q j := by
  rw [← absolute_sum]
  exact Finset.sum_le_sum fun i _ => prefix_majorant A q i j

private theorem scaled_prefix {n : ℕ} (A : Kernel n) (r : ℝ)
    (h : ∀ i j, A i j = r * |A i j|) (q : ℕ) (i j : Fin (n + 1)) :
    applyPrefix A (basis j) q i = r ^ q * applyPrefix (absoluteKernel A) (basis j) q i := by
  induction q generalizing i with
  | zero => simp [applyPrefix]
  | succ q ih =>
    simp only [applyPrefix, applyKernel, absoluteKernel, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [ih k, pow_succ]
    calc
      _ = (r * |A i k|) * (r ^ q * applyPrefix (absoluteKernel A) (basis j) q k) := by
        conv_lhs => lhs; exact h i k
      _ = _ := by ring

/-- A common entrywise sign makes the envelope exact. -/
theorem common_sign_exact {n : ℕ} (A : Kernel n)
    (h : (∀ i j, 0 ≤ A i j) ∨ (∀ i j, A i j ≤ 0)) (q : ℕ) (j : Fin (n + 1)) :
    columnNorm A q j = envelope A q j := by
  obtain ⟨r, hr, hscale⟩ : ∃ r : ℝ, |r| = 1 ∧ ∀ i j, A i j = r * |A i j| := by
    rcases h with pos | neg
    · exact ⟨1, abs_one, fun i j => by simp [abs_of_nonneg (pos i j)]⟩
    · exact ⟨-1, by norm_num, fun i j => by simp [abs_of_nonpos (neg i j)]⟩
  rw [← absolute_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [scaled_prefix A r hscale, abs_mul, abs_pow, hr, one_pow, one_mul]
  exact abs_of_nonneg ((abs_nonneg _).trans (prefix_majorant A q i j))

private theorem maxColumn_le {n : ℕ} {v : Column n} {a : ℝ} (h : ∀ j, v j ≤ a) :
    maxColumn v ≤ a := Finset.sup'_le _ _ fun j _ => h j

private theorem le_maxColumn {n : ℕ} (v : Column n) (j : Fin (n + 1)) :
    v j ≤ maxColumn v := Finset.le_sup' v (Finset.mem_univ j)

private theorem lower_nonnegative {n : ℕ} (A : Kernel n) (seen : Finset (Fin (n + 1))) (q : ℕ) :
    0 ≤ lower A seen q := by
  have hn (i : Fin (n + 1)) : 0 ≤ columnNorm A q i :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  unfold lower
  split
  · exact (hn 0).trans (le_maxColumn _ 0)
  · exact le_trans (show 0 ≤ (if (0 : Fin (n + 1)) ∈ seen then columnNorm A q 0 else 0) by
      split <;> simp [hn])
      (le_maxColumn (fun j => if j ∈ seen then columnNorm A q j else 0) 0)

/-- Adding exact probes narrows the interval around each power norm. -/
theorem nested_bounds {n : ℕ} (A : Kernel n) (seen more : Finset (Fin (n + 1)))
    (h : seen ⊆ more) (q : ℕ) :
    lower A seen q ≤ lower A more q ∧ lower A more q ≤ normPower A q ∧
      normPower A q ≤ upper A more q ∧ upper A more q ≤ upper A seen q := by
  by_cases one : q = 1
  · simp [lower, upper, one]
  have hn (i : Fin (n + 1)) : 0 ≤ columnNorm A q i :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have henv (i : Fin (n + 1)) : 0 ≤ envelope A q i := (hn i).trans (column_majorant A q i)
  have lower_mono : lower A seen q ≤ lower A more q := by
    simp only [lower, ite_eq_right one]
    apply maxColumn_le
    intro j
    by_cases inSeen : j ∈ seen
    · have inMore := h inSeen
      simpa [inSeen, inMore] using
        le_maxColumn (fun j => if j ∈ more then columnNorm A q j else 0) j
    · simpa [inSeen, lower, one] using lower_nonnegative A more q
  have bounds (seen : Finset (Fin (n + 1))) :
      lower A seen q ≤ normPower A q ∧ normPower A q ≤ upper A seen q := by
    simp only [normPower, lower, upper, ite_eq_right one]
    constructor
    · apply maxColumn_le
      intro j
      split
      · exact le_maxColumn _ j
      · exact (hn j).trans (le_maxColumn _ j)
    · apply maxColumn_le
      intro j
      by_cases hj : j ∈ seen
      · apply le_max_of_le_left
        simpa [hj] using
          le_maxColumn (fun j => if j ∈ seen then columnNorm A q j else 0) j
      · apply le_max_of_le_right
        exact (column_majorant A q j).trans (by
          simpa [hj] using (le_maxColumn (fun j => if j ∈ seen then 0 else envelope A q j) j))
  refine ⟨lower_mono, (bounds more).1, (bounds more).2, ?_⟩
  have hlo : lower A more q ≤ upper A seen q := (bounds more).1.trans (bounds seen).2
  simp only [upper, ite_eq_right one] at hlo ⊢
  refine max_le hlo (le_max_of_le_right (maxColumn_le fun j => ?_))
  by_cases inMore : j ∈ more
  · simp only [inMore, ite_true]
    exact (show 0 ≤ (if j ∈ seen then 0 else envelope A q j) by
      split <;> simp [henv]).trans (le_maxColumn (fun j => if j ∈ seen then 0 else envelope A q j) j)
  · have inSeen : j ∉ seen := fun hj => inMore (h hj)
    simpa [inSeen, inMore] using le_maxColumn (fun j => if j ∈ seen then 0 else envelope A q j) j

private theorem feasible_mono {available : Finset ℕ} {maxPass : ℕ} {theta : ℕ → ℝ}
    {time : ℝ} (ht : 0 ≤ time) {a b : ℕ → ℝ} (h : ∀ q, a q ≤ b q) {plan : Plan}
    (hb : feasible available maxPass theta time b plan) :
    feasible available maxPass theta time a plan := by
  exact ⟨hb.1, fun q hq => (mul_le_mul_of_nonneg_left (h q) (pow_nonneg ht q)).trans (hb.2 q hq)⟩

/-- The least feasible plans at the interval ends bracket the exact optimum. -/
theorem plans_bracket {available : Finset ℕ} {maxPass : ℕ} {theta : ℕ → ℝ}
    {time : ℝ} (ht : 0 ≤ time) {lo actual hi : ℕ → ℝ}
    (hlo : ∀ q, lo q ≤ actual q) (hhi : ∀ q, actual q ≤ hi q) (a b c : Plan)
    (ha : optimal available maxPass theta time lo a)
    (hb : optimal available maxPass theta time actual b)
    (hc : optimal available maxPass theta time hi c) :
    planLE a b ∧ planLE b c := by
  exact ⟨ha.2 b (feasible_mono ht hlo hb.1), hb.2 c (feasible_mono ht hhi hc.1)⟩

/-- A lower-end optimum feasible at the upper end is optimal for the true norms. -/
theorem plan_certificate {available : Finset ℕ} {maxPass : ℕ} {theta : ℕ → ℝ}
    {time : ℝ} (ht : 0 ≤ time) {lo actual hi : ℕ → ℝ}
    (hlo : ∀ q, lo q ≤ actual q) (hhi : ∀ q, actual q ≤ hi q) (plan : Plan)
    (hl : optimal available maxPass theta time lo plan)
    (hu : feasible available maxPass theta time hi plan) :
    optimal available maxPass theta time actual plan := by
  exact ⟨feasible_mono ht hhi hu, fun o ho => hl.2 o (feasible_mono ht hlo ho)⟩

/-- A failed upper-end test identifies an uninspected column attaining that bound. -/
theorem blocking_probe {n : ℕ} (A : Kernel n) (seen : Finset (Fin (n + 1)))
    {available : Finset ℕ} {maxPass : ℕ} {theta : ℕ → ℝ} {time : ℝ}
    (ht : 0 ≤ time) (plan : Plan)
    (hl : feasible available maxPass theta time (lower A seen) plan)
    (hu : ¬feasible available maxPass theta time (upper A seen) plan) :
    ∃ q ∈ requiredPowers plan.passIndex, ∃ j,
      j ∉ seen ∧ q ≠ 1 ∧ envelope A q j = upper A seen q ∧
      ((plan.scaling : ℝ) * theta plan.degree) ^ q < time ^ q * envelope A q j := by
  classical
  have hfail : ¬ ∀ q ∈ requiredPowers plan.passIndex,
      time ^ q * upper A seen q ≤ ((plan.scaling : ℝ) * theta plan.degree) ^ q :=
    fun h => hu ⟨hl.1, h⟩
  push Not at hfail
  obtain ⟨q, hq, failure⟩ := hfail
  have gap : lower A seen q < upper A seen q := by
    by_contra! h
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left h (pow_nonneg ht q)).trans (hl.2 q hq))) failure
  have one : q ≠ 1 := by
    rintro rfl
    simp [lower, upper] at gap
  let v : Column n := fun j => if j ∈ seen then 0 else envelope A q j
  have hmax : upper A seen q = max (lower A seen q) (maxColumn v) := by simp [upper, one, v]
  have strict : lower A seen q < maxColumn v := by
    rw [hmax, lt_max_iff] at gap
    exact gap.resolve_left (lt_irrefl _)
  have upper_eq : upper A seen q = maxColumn v := hmax.trans (max_eq_right strict.le)
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ) (by simp) v
  have unseen : j ∉ seen := by
    intro hj'
    have zero : maxColumn v = 0 := by simpa [v, hj', maxColumn] using hj
    exact (not_lt_of_ge (lower_nonnegative A seen q)) (zero ▸ strict)
  have equal : envelope A q j = upper A seen q :=
    (by simpa [v, unseen, maxColumn] using hj.symm : envelope A q j = maxColumn v).trans upper_eq.symm
  exact ⟨q, hq, j, unseen, one, equal, equal.symm ▸ failure⟩

/-- The interval becomes exact after every column has been inspected. -/
theorem all_columns_exact {n : ℕ} (A : Kernel n) (q : ℕ) :
    lower A Finset.univ q = normPower A q ∧ upper A Finset.univ q = normPower A q := by
  by_cases h : q = 1
  · simp [lower, upper, h]
  have hlo : lower A Finset.univ q = normPower A q := by simp [lower, h, normPower]
  have hzero : maxColumn (fun _ : Fin (n + 1) => 0) = 0 :=
    le_antisymm (maxColumn_le fun _ => le_rfl) (le_maxColumn (fun _ : Fin (n + 1) => 0) 0)
  have hpos := lower_nonnegative A Finset.univ q
  refine ⟨hlo, ?_⟩
  simpa [upper, h, hzero, max_eq_left hpos] using hlo

end SharedTaylor
