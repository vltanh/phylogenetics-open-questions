import QuartetEvidence.Defs

noncomputable section
open scoped BigOperators
namespace QuartetEvidence

lemma first_ne_second (axis : Fin 3) : first axis ≠ second axis := by
  fin_cases axis <;> decide

/-- Exact expectation of a contrast multiplier, with no independence between coordinates. -/
theorem multiplier_average {Ω : Type*} [Fintype Ω] (p : Ω → ℝ)
    (label : Ω → Fin 3) (b : ℝ) (i j : Fin 3) :
    avg p (fun x => multiplier b i j (label x)) =
      (∑ x, p x) + b * (mass p label i - mass p label j) := by
  classical
  unfold avg multiplier mass
  calc
    (∑ x, p x * (1 + b * ((if label x = i then 1 else 0) -
        (if label x = j then 1 else 0)))) =
      ∑ x, (p x + b * ((if label x = i then p x else 0) -
        (if label x = j then p x else 0))) := by
          apply Finset.sum_congr rfl
          intro x hx
          split_ifs <;> ring
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.mul_sum,
      Finset.sum_sub_distrib]

/-- Every bet in [-1,1] gives a nonnegative multiplier. -/
theorem multiplier_nonneg (b : ℝ) (hb : -1 ≤ b ∧ b ≤ 1)
    (i j z : Fin 3) (hij : i ≠ j) : 0 ≤ multiplier b i j z := by
  unfold multiplier
  by_cases hi : z = i
  · have hj : z ≠ j := by intro h; exact hij (hi.symm.trans h)
    simp [hi, hj]
    linarith [hb.1]
  · by_cases hj : z = j
    · simp [hi, hj]
      linarith [hb.2]
    · simp [hi, hj]

/-- The beta-predictive bet is always strictly inside the admissible interval. -/
theorem beta_bet_bounds (a b : ℕ) : -1 < betaBet a b ∧ betaBet a b < 1 := by
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hd : (0 : ℝ) < a + b + 2 := by positivity
  unfold betaBet
  constructor
  · apply (lt_div_iff₀ hd).2
    linarith
  · apply (div_lt_iff₀ hd).2
    linarith

/-- The implementation's two predictive multipliers. -/
theorem beta_predictive_factors (a b : ℕ) :
    1 + betaBet a b = 2 * (a + 1) / (a + b + 2) ∧
    1 - betaBet a b = 2 * (b + 1) / (a + b + 2) := by
  have hd : (a : ℝ) + b + 2 ≠ 0 := by positivity
  unfold betaBet
  constructor <;> field_simp <;> ring

lemma rfact_pos (n : ℕ) : 0 < rfact n := by
  induction n with
  | zero => norm_num [rfact]
  | succ n ih => simpa only [rfact] using mul_pos (by positivity : (0 : ℝ) < n + 1) ih

/-- The count likelihood ratio is initialized at one. -/
theorem pair_capital_zero : pairCapital 0 0 = 1 := by
  norm_num [pairCapital, rfact]

/-- Exact update for observing the first member of a pair. -/
theorem pair_capital_left (a b : ℕ) :
    pairCapital (a + 1) b = pairCapital a b * (1 + betaBet a b) := by
  rw [(beta_predictive_factors a b).1]
  unfold pairCapital
  rw [show a + 1 + b = (a + b) + 1 by omega]
  rw [pow_succ, rfact, rfact]
  have hf : rfact (a + b + 1) ≠ 0 := ne_of_gt (rfact_pos _)
  have hd : (a : ℝ) + b + 2 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- Symmetry of the two count labels. -/
lemma pair_capital_symm (a b : ℕ) : pairCapital a b = pairCapital b a := by
  unfold pairCapital
  rw [Nat.add_comm b a]
  ring

/-- Exact update for observing the second member of a pair. -/
theorem pair_capital_right (a b : ℕ) :
    pairCapital a (b + 1) = pairCapital a b * (1 - betaBet a b) := by
  rw [pair_capital_symm a (b + 1), pair_capital_left b a,
    pair_capital_symm b a]
  congr 1
  unfold betaBet
  have hd : (a : ℝ) + b + 2 ≠ 0 := by positivity
  have hd' : (b : ℝ) + a + 2 ≠ 0 := by positivity
  field_simp
  ring

/-- Predictable sparse sampling preserves admissibility of the concrete count strategy. -/
theorem beta_strategy_bounds {Ω : Type*} (label : Ω → Fin 3) (axis : Fin 3)
    (use : List Ω → Bool) (h : List Ω) :
    -1 ≤ betaStrategy label axis use h ∧ betaStrategy label axis use h ≤ 1 := by
  unfold betaStrategy
  split
  · exact ⟨(beta_bet_bounds _ _).1.le, (beta_bet_bounds _ _).2.le⟩
  · norm_num

/-- The recursive process equals the factorial formula on the actual selected counts. -/
theorem beta_wealth_counts {Ω : Type*} (label : Ω → Fin 3) (axis : Fin 3)
    (use : List Ω → Bool) (h : List Ω) :
    wealth (factor label axis (betaStrategy label axis use)) h =
      pairCapital (pairCounts label axis use h).1 (pairCounts label axis use h).2 := by
  induction h with
  | nil => simpa only [wealth, pairCounts] using pair_capital_zero.symm
  | cons x h ih =>
      simp only [wealth, factor, betaStrategy, pairCounts]
      rw [ih]
      by_cases hu : use h = true
      · simp only [hu, if_true]
        by_cases hi : label x = first axis
        · have hj : label x ≠ second axis := by
            intro hj
            exact first_ne_second axis (hi.symm.trans hj)
          simp only [hi, hj, if_true, if_false, multiplier, sub_zero, mul_one]
          exact (pair_capital_left _ _).symm
        · by_cases hj : label x = second axis
          · simp only [hi, hj, if_false, if_true, multiplier, zero_sub,
              mul_neg, mul_one]
            simpa only [sub_eq_add_neg] using (pair_capital_right _ _).symm
          · simp [hi, hj, multiplier]
      · simp [hu, multiplier]

lemma wealth_nonneg {Ω : Type*} (f : List Ω → Ω → ℝ)
    (hf : ∀ h x, 0 ≤ f h x) (h : List Ω) : 0 ≤ wealth f h := by
  induction h with
  | nil => simp [wealth]
  | cons x h ih => exact mul_nonneg ih (hf h x)

lemma stopped_mono {Ω : Type*} [Fintype Ω] (p : List Ω → Ω → ℝ)
    (hp : ∀ h x, 0 ≤ p h x) (stop : List Ω → Bool)
    {f g : List Ω → ℝ} (hfg : ∀ h, f h ≤ g h) (n : ℕ) (h : List Ω) :
    stopped p stop f n h ≤ stopped p stop g n h := by
  induction n generalizing h with
  | zero => exact hfg h
  | succ n ih =>
      simp only [stopped]
      split
      · exact hfg h
      · exact Finset.sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (ih (x :: h)) (hp h x))

lemma stopped_const {Ω : Type*} [Fintype Ω] (p : List Ω → Ω → ℝ)
    (hs : ∀ h, ∑ x, p h x = 1) (stop : List Ω → Bool)
    (c : ℝ) (n : ℕ) (h : List Ω) : stopped p stop (fun _ => c) n h = c := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
      simp only [stopped]
      split
      · rfl
      · simp_rw [ih]
        rw [← Finset.sum_mul, hs, one_mul]

lemma stopped_smul {Ω : Type*} [Fintype Ω] (p : List Ω → Ω → ℝ)
    (stop : List Ω → Bool) (c : ℝ) (f : List Ω → ℝ) (n : ℕ) (h : List Ω) :
    stopped p stop (fun h => c * f h) n h = c * stopped p stop f n h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
      simp only [stopped]
      split
      · rfl
      · simp_rw [ih]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x hx
        ring

lemma stopped_sum {Ω Q : Type*} [Fintype Ω] (p : List Ω → Ω → ℝ)
    (stop : List Ω → Bool) (s : Finset Q) (f : Q → List Ω → ℝ)
    (n : ℕ) (h : List Ω) :
    stopped p stop (fun h => ∑ q ∈ s, f q h) n h =
      ∑ q ∈ s, stopped p stop (f q) n h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
      simp only [stopped]
      split
      · simp_all
      · simp_all only [ite_false]
        simp_rw [ih, Finset.mul_sum]
        rw [Finset.sum_comm]

/-- Finite-horizon optional stopping, proved by backward induction. -/
theorem stopped_capital_le {Ω : Type*} [Fintype Ω] (p : List Ω → Ω → ℝ)
    (hp : ∀ h x, 0 ≤ p h x) (stop : List Ω → Bool) (w : List Ω → ℝ)
    (hstep : ∀ h, (∑ x, p h x * w (x :: h)) ≤ w h)
    (n : ℕ) (h : List Ω) : stopped p stop w n h ≤ w h := by
  induction n generalizing h with
  | zero => exact le_rfl
  | succ n ih =>
      simp only [stopped]
      split
      · exact le_rfl
      · exact (Finset.sum_le_sum (fun x hx =>
          mul_le_mul_of_nonneg_left (ih (x :: h)) (hp h x))).trans (hstep h)

/-- The axis-null condition implies the actual process equality; it is not assumed. -/
theorem axis_step {Ω : Type*} [Fintype Ω] (p : List Ω → Ω → ℝ)
    (hs : ∀ h, ∑ x, p h x = 1) (label : Ω → Fin 3)
    (axis : Fin 3) (bet : List Ω → ℝ) (hn : AxisNull p label axis)
    (h : List Ω) :
    (∑ x, p h x * wealth (factor label axis bet) (x :: h)) =
      wealth (factor label axis bet) h := by
  have hm : avg (p h) (factor label axis bet h) = 1 := by
    unfold factor
    rw [multiplier_average, hs h, hn h, sub_self, mul_zero, add_zero]
  calc
    _ = wealth (factor label axis bet) h * avg (p h) (factor label axis bet h) := by
      unfold avg
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      simp only [wealth]
      ring
    _ = _ := by rw [hm, mul_one]

lemma cut_le_axis {Ω : Type*} (label : Ω → Fin 3)
    (bet : Fin 3 → List Ω → ℝ) (axis : Fin 3) (h : List Ω) :
    cutEvidence label bet h ≤ wealth (factor label axis (bet axis)) h := by
  fin_cases axis
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

/-- Cut evidence is nonnegative for all histories, including the singular star. -/
theorem cut_nonneg {Ω : Type*} (label : Ω → Fin 3)
    (bet : Fin 3 → List Ω → ℝ) (hb : ∀ axis h, -1 ≤ bet axis h ∧ bet axis h ≤ 1)
    (h : List Ω) : 0 ≤ cutEvidence label bet h := by
  have hw (axis : Fin 3) : 0 ≤ wealth (factor label axis (bet axis)) h := by
    apply wealth_nonneg
    intro h x
    exact multiplier_nonneg _ (hb axis h) _ _ _ (first_ne_second axis)
  exact le_min (hw 0) (le_min (hw 1) (hw 2))

/-- A finite-horizon e-value for the union null at every common stopping rule. -/
theorem stopped_cut_evalue {Ω : Type*} [Fintype Ω] (p : List Ω → Ω → ℝ)
    (hp : ∀ h x, 0 ≤ p h x) (hs : ∀ h, ∑ x, p h x = 1)
    (stop : List Ω → Bool) (label : Ω → Fin 3)
    (bet : Fin 3 → List Ω → ℝ) (hn : ∃ axis, AxisNull p label axis)
    (n : ℕ) : stopped p stop (cutEvidence label bet) n [] ≤ 1 := by
  obtain ⟨axis, hn⟩ := hn
  calc
    _ ≤ stopped p stop (wealth (factor label axis (bet axis))) n [] :=
      stopped_mono p hp stop (cut_le_axis label bet axis) n []
    _ ≤ wealth (factor label axis (bet axis)) [] :=
      stopped_capital_le p hp stop _ (fun h => (axis_step p hs label axis (bet axis) hn h).le) n []
    _ = 1 := rfl

/-- A finite stopping-tree bound for any crossing event dominated by capital. -/
theorem hit_capital_bound {Ω : Type*} [Fintype Ω] (p : List Ω → Ω → ℝ)
    (hp : ∀ h x, 0 ≤ p h x) (event : List Ω → Bool) (w : List Ω → ℝ)
    (hw : ∀ h, 0 ≤ w h) (hstep : ∀ h, ∑ x, p h x * w (x :: h) ≤ w h)
    (c : ℝ) (hc : 0 ≤ c) (hcross : ∀ h, event h = true → 1 ≤ c * w h)
    (n : ℕ) (h : List Ω) : hitProb p event n h ≤ c * w h := by
  induction n generalizing h with
  | zero =>
      simp only [hitProb]
      split
      · exact hcross h (by assumption)
      · exact mul_nonneg hc (hw h)
  | succ n ih =>
      simp only [hitProb]
      split
      · exact hcross h (by assumption)
      · calc
          _ ≤ ∑ x, p h x * (c * w (x :: h)) :=
            Finset.sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (ih (x :: h)) (hp h x))
          _ = c * ∑ x, p h x * w (x :: h) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro x hx
            ring
          _ ≤ c * w h := mul_le_mul_of_nonneg_left (hstep h) hc

/-- Anytime, through every finite horizon: probability of a cut-null rejection is at most δ. -/
theorem cut_crossing_bound {Ω : Type*} [Fintype Ω] (p : List Ω → Ω → ℝ)
    (hp : ∀ h x, 0 ≤ p h x) (hs : ∀ h, ∑ x, p h x = 1)
    (label : Ω → Fin 3) (bet : Fin 3 → List Ω → ℝ)
    (hb : ∀ axis h, -1 ≤ bet axis h ∧ bet axis h ≤ 1)
    (hn : ∃ axis, AxisNull p label axis) (δ : ℝ) (hδ : 0 ≤ δ)
    (event : List Ω → Bool) (hevent : ∀ h, event h = true → 1 ≤ δ * cutEvidence label bet h)
    (n : ℕ) : hitProb p event n [] ≤ δ := by
  obtain ⟨axis, hn⟩ := hn
  have hw (h : List Ω) : 0 ≤ wealth (factor label axis (bet axis)) h := by
    apply wealth_nonneg
    intro h x
    exact multiplier_nonneg _ (hb axis h) _ _ _ (first_ne_second axis)
  have hcross (h : List Ω) (hh : event h = true) :
      1 ≤ δ * wealth (factor label axis (bet axis)) h :=
    (hevent h hh).trans (mul_le_mul_of_nonneg_left (cut_le_axis label bet axis h) hδ)
  simpa only [wealth, mul_one] using hit_capital_bound p hp event
    (wealth (factor label axis (bet axis))) hw
    (fun h => (axis_step p hs label axis (bet axis) hn h).le) δ hδ hcross n []

/-- Familywise probability of ever making a false cut rejection, through any finite horizon. -/
theorem familywise_crossing_bound {Ω Q : Type*} [Fintype Ω] [DecidableEq Q]
    (p : List Ω → Ω → ℝ) (hp : ∀ h x, 0 ≤ p h x)
    (hs : ∀ h, ∑ x, p h x = 1) (nulls : Finset Q)
    (label : Q → Ω → Fin 3) (bet : Q → Fin 3 → List Ω → ℝ)
    (hb : ∀ q axis h, -1 ≤ bet q axis h ∧ bet q axis h ≤ 1)
    (hn : ∀ q ∈ nulls, ∃ axis, AxisNull p (label q) axis)
    (δ : Q → ℝ) (hδ : ∀ q ∈ nulls, 0 ≤ δ q)
    (event : List Ω → Bool)
    (hevent : ∀ h, event h = true →
      ∃ q ∈ nulls, 1 ≤ δ q * cutEvidence (label q) (bet q) h)
    (n : ℕ) : hitProb p event n [] ≤ ∑ q ∈ nulls, δ q := by
  classical
  let axes : Q → Fin 3 := fun q =>
    if hq : q ∈ nulls then Classical.choose (hn q hq) else 0
  have haxes (q : Q) (hq : q ∈ nulls) : AxisNull p (label q) (axes q) := by
    simpa only [axes, dif_pos hq] using Classical.choose_spec (hn q hq)
  let u : Q → List Ω → ℝ := fun q => wealth (factor (label q) (axes q) (bet q (axes q)))
  let w : List Ω → ℝ := fun h => ∑ q ∈ nulls, δ q * u q h
  have hu (q : Q) (h : List Ω) : 0 ≤ u q h := by
    apply wealth_nonneg
    intro h x
    exact multiplier_nonneg _ (hb q (axes q) h) _ _ _ (first_ne_second (axes q))
  have hw (h : List Ω) : 0 ≤ w h :=
    Finset.sum_nonneg (fun q hq => mul_nonneg (hδ q hq) (hu q h))
  have hstep (h : List Ω) : ∑ x, p h x * w (x :: h) ≤ w h := by
    apply le_of_eq
    dsimp [w]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q hq
    calc
      (∑ x, p h x * (δ q * u q (x :: h))) =
          δ q * ∑ x, p h x * u q (x :: h) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x hx
        ring
      _ = δ q * u q h := by rw [axis_step p hs (label q) (axes q)
        (bet q (axes q)) (haxes q hq) h]
  have hcross (h : List Ω) (hh : event h = true) : 1 ≤ 1 * w h := by
    obtain ⟨q, hq, he⟩ := hevent h hh
    have hle : δ q * cutEvidence (label q) (bet q) h ≤ δ q * u q h :=
      mul_le_mul_of_nonneg_left (cut_le_axis (label q) (bet q) (axes q) h) (hδ q hq)
    have hsingle : δ q * u q h ≤ w h :=
      Finset.single_le_sum (fun r hr => mul_nonneg (hδ r hr) (hu r h)) hq
    simpa only [one_mul] using he.trans (hle.trans hsingle)
  have main := hit_capital_bound p hp event w hw hstep 1 (by norm_num) hcross n []
  simpa only [w, u, wealth, mul_one, one_mul] using main

/-- Deterministic e-BH self-consistency implies the exact false-discovery inequality. -/
theorem fdp_bound {Q : Type*} [DecidableEq Q] (nulls rejected : Finset Q)
    (m : ℕ) (hm : 0 < m) (α : ℝ) (hα : 0 ≤ α)
    (e : Q → ℝ) (he : ∀ q ∈ nulls, 0 ≤ e q)
    (hsc : SelfConsistent m α e rejected) :
    fdp nulls rejected ≤ α / m * ∑ q ∈ nulls, e q := by
  classical
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  by_cases hr : rejected = ∅
  · subst rejected
    simp only [fdp, Finset.empty_inter, Finset.card_empty, Nat.cast_zero, zero_div]
    exact mul_nonneg (div_nonneg hα hmR.le) (Finset.sum_nonneg he)
  · have hrc : 0 < rejected.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hr)
    have hrcR : (0 : ℝ) < rejected.card := Nat.cast_pos.mpr hrc
    have hone : (1 : ℝ) ≤ rejected.card := by exact_mod_cast hrc
    have each (q : Q) (hq : q ∈ rejected ∩ nulls) :
        1 / (rejected.card : ℝ) ≤ α / m * e q := by
      have hq' := hsc q (Finset.mem_inter.mp hq).1
      apply (div_le_iff₀ hrcR).2
      have hquot : (1 : ℝ) ≤ (α * (rejected.card : ℝ) * e q) / (m : ℝ) :=
        (le_div_iff₀ hmR).2 (by simpa only [one_mul] using hq')
      convert hquot using 1 <;> ring
    calc
      fdp nulls rejected = ∑ q ∈ rejected ∩ nulls, (1 / (rejected.card : ℝ)) := by
        simp [fdp, max_eq_right hone, div_eq_mul_inv]
      _ ≤ ∑ q ∈ rejected ∩ nulls, (α / m * e q) := Finset.sum_le_sum each
      _ = α / m * ∑ q ∈ rejected ∩ nulls, e q := (Finset.mul_sum _ _ _).symm
      _ ≤ α / m * ∑ q ∈ nulls, e q := by
        apply mul_le_mul_of_nonneg_left _ (div_nonneg hα hmR.le)
        exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
          (fun q hq hnot => he q hq)

/-- Any feasible e-BH threshold gives a self-consistent rejection set. -/
theorem threshold_selfconsistent {Q : Type*} [DecidableEq Q]
    (all : Finset Q) (α : ℝ) (hα : 0 ≤ α) (e : Q → ℝ)
    (he : ∀ q ∈ all, 0 ≤ e q) (k : ℕ)
    (hk : k ≤ (thresholdSet all α e k).card) :
    SelfConsistent all.card α e (thresholdSet all α e k) := by
  classical
  intro q hq
  have hmem := Finset.mem_filter.mp hq
  have hkc : (k : ℝ) ≤ (thresholdSet all α e k).card := by exact_mod_cast hk
  exact hmem.2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hkc hα) (he q hmem.1))

/-- Main finite-sample guarantee: common-stopping FDR under arbitrary within-locus dependence. -/
theorem stopped_fdr {Ω Q : Type*} [Fintype Ω] [DecidableEq Q]
    (p : List Ω → Ω → ℝ) (hp : ∀ h x, 0 ≤ p h x)
    (hs : ∀ h, ∑ x, p h x = 1) (stop : List Ω → Bool)
    (nulls : Finset Q) (m : ℕ) (hm : 0 < m) (α : ℝ) (hα : 0 ≤ α)
    (label : Q → Ω → Fin 3) (bet : Q → Fin 3 → List Ω → ℝ)
    (hb : ∀ q axis h, -1 ≤ bet q axis h ∧ bet q axis h ≤ 1)
    (hn : ∀ q ∈ nulls, ∃ axis, AxisNull p (label q) axis)
    (rejected : List Ω → Finset Q)
    (hsc : ∀ h, SelfConsistent m α (fun q => cutEvidence (label q) (bet q) h) (rejected h))
    (n : ℕ) :
    stopped p stop (fun h => fdp nulls (rejected h)) n [] ≤ α * nulls.card / m := by
  have hmR : (0 : ℝ) ≤ m := (Nat.cast_pos.mpr hm).le
  calc
    _ ≤ stopped p stop (fun h => α / m * ∑ q ∈ nulls,
        cutEvidence (label q) (bet q) h) n [] := by
      apply stopped_mono p hp stop
      intro h
      exact fdp_bound nulls (rejected h) m hm α hα _
        (fun q hq => cut_nonneg (label q) (bet q) (hb q) h) (hsc h)
    _ = α / m * ∑ q ∈ nulls,
        stopped p stop (cutEvidence (label q) (bet q)) n [] := by
      rw [stopped_smul, stopped_sum]
    _ ≤ α / m * ∑ _q ∈ nulls, (1 : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hα hmR)
      exact Finset.sum_le_sum (fun q hq =>
        stopped_cut_evalue p hp hs stop (label q) (bet q) (hn q hq) n)
    _ = α * nulls.card / m := by simp; ring

/-- The usual FDR level follows when the number of true nulls does not exceed the universe. -/
theorem stopped_fdr_level {Ω Q : Type*} [Fintype Ω] [DecidableEq Q]
    (p : List Ω → Ω → ℝ) (hp : ∀ h x, 0 ≤ p h x)
    (hs : ∀ h, ∑ x, p h x = 1) (stop : List Ω → Bool)
    (nulls : Finset Q) (m : ℕ) (hm : 0 < m) (hcard : nulls.card ≤ m)
    (α : ℝ) (hα : 0 ≤ α) (label : Q → Ω → Fin 3)
    (bet : Q → Fin 3 → List Ω → ℝ)
    (hb : ∀ q axis h, -1 ≤ bet q axis h ∧ bet q axis h ≤ 1)
    (hn : ∀ q ∈ nulls, ∃ axis, AxisNull p (label q) axis)
    (rejected : List Ω → Finset Q)
    (hsc : ∀ h, SelfConsistent m α (fun q => cutEvidence (label q) (bet q) h) (rejected h))
    (n : ℕ) : stopped p stop (fun h => fdp nulls (rejected h)) n [] ≤ α := by
  have hcast : (nulls.card : ℝ) ≤ m := by exact_mod_cast hcard
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  exact (stopped_fdr p hp hs stop nulls m hm α hα label bet hb hn rejected hsc n).trans
    ((div_le_iff₀ hmR).2 (mul_le_mul_of_nonneg_left hcast hα))

/-- A universal one-locus cut-null e-factor is necessarily pointwise at most one. -/
theorem universal_one_locus_iff (g : Fin 3 → ℝ) :
    (∀ p : Fin 3 → ℝ, ProbVector p → CutVector p → ∑ i, p i * g i ≤ 1) ↔
      ∀ i, g i ≤ 1 := by
  classical
  constructor
  · intro h i
    let p : Fin 3 → ℝ := fun j => if j = i then 1 else 0
    have hp : ProbVector p := by
      constructor
      · intro j
        dsimp [p]
        split_ifs <;> norm_num
      · simp [p]
    have hc : CutVector p := by
      fin_cases i
      · exact ⟨2, by norm_num [p, first, second]⟩
      · exact ⟨1, by norm_num [p, first, second]⟩
      · exact ⟨0, by norm_num [p, first, second]⟩
    simpa [p] using h p hp hc
  · intro h p hp hc
    calc
      (∑ i, p i * g i) ≤ ∑ i, p i * 1 :=
        Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (h i) (hp.1 i))
      _ = 1 := by simpa using hp.2

/-- Selecting a bet using the current correlated locus can invalidate the guarantee. -/
theorem current_locus_selection_bias (b : ℝ) (hb : 0 < b) :
    (1 / 2 : ℝ) * (1 + b) + (1 / 2 : ℝ) * 1 = 1 + b / 2 ∧
    1 < (1 / 2 : ℝ) * (1 + b) + (1 / 2 : ℝ) * 1 := by
  constructor <;> linarith

end QuartetEvidence
