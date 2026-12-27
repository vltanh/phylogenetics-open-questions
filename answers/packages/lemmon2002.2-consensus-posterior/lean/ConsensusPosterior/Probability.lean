import ConsensusPosterior.Defs

noncomputable section
open scoped BigOperators Topology
open Filter

namespace ConsensusPosterior

theorem coordinate_sum (r : ℝ) (a : Quartet) : ∑ b, coordinate r a b = 1 := by
  fin_cases a <;> norm_num [coordinate, Fin.sum_univ_succ] <;> ring

theorem coordinate_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (a b : Quartet) :
    0 ≤ coordinate r a b := by
  unfold coordinate
  split_ifs <;> linarith

theorem coordinate_bad (r : ℝ) (a : Quartet) :
    ∑ b, coordinate r a b * bad b = (1-r)*bad a := by
  fin_cases a <;> norm_num [coordinate, bad, Fin.sum_univ_succ] <;> ring

theorem coordinate_no_new_bad (r : ℝ) {a b : Quartet} (hb : b ≠ 0) (hab : b ≠ a) :
    coordinate r a b = 0 := by
  simp [coordinate, hb, hab]

theorem kernel_sum {n : ℕ} (rate : State n → Fin n → ℝ) (x : State n) :
    ∑ y, kernel rate x y = 1 := by
  classical
  by_cases hm : mono x
  · simp [kernel, hm]
  · simp only [kernel, hm, if_false]
    rw [← Fintype.prod_sum]
    simp only [coordinate_sum, Finset.prod_const_one]

theorem kernel_nonneg {n : ℕ} (rate : State n → Fin n → ℝ)
    (hr : ∀ x i, 0 ≤ rate x i ∧ rate x i ≤ 1) (x y : State n) :
    0 ≤ kernel rate x y := by
  classical
  unfold kernel
  split_ifs
  · norm_num
  · norm_num
  · exact Finset.prod_nonneg (fun i _ => coordinate_nonneg (hr x i).1 (hr x i).2 _ _)

private theorem product_marginal {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] (w : α → β → ℝ) (hw : ∀ i, ∑ b, w i b = 1) (i : α) (g : β → ℝ) :
    (∑ y : α → β, (∏ j, w j (y j)) * g (y i)) = ∑ b, w i b * g b := by
  classical
  have hp (y : α → β) :
      (∏ j, w j (y j))*g (y i) =
        ∏ j, if j=i then w j (y j)*g (y j) else w j (y j) := by
    calc
      _ = (∏ j, w j (y j)) * ∏ j, if j=i then g (y j) else 1 := by simp
      _ = ∏ j, w j (y j) * (if j=i then g (y j) else 1) :=
        (Finset.prod_mul_distrib).symm
      _ = _ := by
        apply Finset.prod_congr rfl
        intro j hj
        by_cases hji : j=i <;> simp [hji]
  simp_rw [hp]
  let f (j : α) (b : β) := if j = i then w j b * g b else w j b
  change (∑ y : α → β, ∏ j, f j (y j)) = _
  rw [← Fintype.prod_sum f]
  dsimp only [f]
  have hs (j : α) :
      (∑ b, if j=i then w j b*g b else w j b) =
        if j=i then (∑ b, w i b*g b) else 1 := by
    by_cases hji : j=i
    · subst j; simp
    · simp [hji, hw j]
  simp_rw [hs]
  simp

theorem kernel_bad_count {n : ℕ} (rate : State n → Fin n → ℝ)
    (x : State n) (hm : ¬mono x) :
    expect (kernel rate x) badCount = ∑ i, (1-rate x i)*bad (x i) := by
  classical
  unfold expect badCount
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [kernel, hm, if_false]
  rw [product_marginal (fun j b => coordinate (rate x j) (x j) b)
    (fun j => coordinate_sum _ _) i bad]
  exact coordinate_bad _ _

theorem bad_nonneg (a : Quartet) : 0 ≤ bad a := by unfold bad; split_ifs <;> norm_num

theorem unsettled_nonneg {n : ℕ} (x : State n) : 0 ≤ unsettled x := by
  unfold unsettled
  split_ifs
  · exact le_rfl
  · exact Finset.sum_nonneg (fun i _ => bad_nonneg _)

theorem unsettled_le_bad_count {n : ℕ} (x : State n) : unsettled x ≤ badCount x := by
  unfold unsettled
  split_ifs
  · exact Finset.sum_nonneg (fun i _ => bad_nonneg _)
  · exact le_rfl

theorem mixed_le_unsettled {n : ℕ} (x : State n) : mixed x ≤ unsettled x := by
  classical
  by_cases hm : mono x
  · simp [mixed, unsettled, hm]
  · have hw : ∃ i, x i ≠ 0 := by
      by_contra hw
      push_neg at hw
      exact hm ⟨0, funext hw⟩
    obtain ⟨i, hi⟩ := hw
    have hsum := Finset.single_le_sum (f:=fun j => bad (x j))
      (fun j _ => bad_nonneg (x j)) (Finset.mem_univ i)
    simpa [mixed, unsettled, hm, badCount, bad, hi] using hsum

theorem kernel_drift {n : ℕ} (rate : State n → Fin n → ℝ)
    (hr : ∀ x i, 0 ≤ rate x i ∧ rate x i ≤ 1) (δ : ℝ)
    (hδ : ∀ x, ¬mono x → ∀ i, δ ≤ rate x i) (x : State n) :
    expect (kernel rate x) unsettled ≤ (1-δ)*unsettled x := by
  classical
  by_cases hm : mono x
  · have hpoint (y : State n) : kernel rate x y = if y = x then 1 else 0 := by
      simp [kernel, hm]
    simp only [expect, hpoint, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, unsettled, hm, mul_zero, le_refl]
  · calc
      expect (kernel rate x) unsettled ≤ expect (kernel rate x) badCount := by
        exact Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left
          (unsettled_le_bad_count y) (kernel_nonneg rate hr x y))
      _ = ∑ i, (1-rate x i)*bad (x i) := kernel_bad_count rate x hm
      _ ≤ ∑ i, (1-δ)*bad (x i) := by
        exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right
          (sub_le_sub_left (hδ x hm i) 1) (bad_nonneg _))
      _ = (1-δ)*unsettled x := by simp [unsettled, hm, badCount, Finset.mul_sum]

theorem kernel_hit_bad {n : ℕ} (rate : State n → Fin n → ℝ)
    (x : State n) (a : Quartet) (ha : a ≠ 0) :
    expect (kernel rate x) (hit a) = hit a x := by
  classical
  by_cases hm : mono x
  · simp [expect, kernel, hm]
  · have hxa : x ≠ (fun _ => a) := fun h => hm ⟨a,h⟩
    have hw : ∃ i, x i ≠ a := by
      by_contra hw
      push_neg at hw
      exact hxa (funext hw)
    obtain ⟨i, hi⟩ := hw
    have hz : kernel rate x (fun _ => a) = 0 := by
      simp only [kernel, hm, if_false]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      exact coordinate_no_new_bad _ ha (Ne.symm hi)
    simp [expect, hit, mul_ite, hxa, hz]

theorem evolve_expect {n : ℕ} (rate : State n → Fin n → ℝ)
    (μ : State n → ℝ) (t : ℕ) (f : State n → ℝ) :
    expect (evolve rate μ (t+1)) f =
      expect (evolve rate μ t) (fun x => expect (kernel rate x) f) := by
  classical
  simp only [expect, evolve, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem evolve_nonneg {n : ℕ} (rate : State n → Fin n → ℝ)
    (hr : ∀ x i, 0 ≤ rate x i ∧ rate x i ≤ 1)
    (μ : State n → ℝ) (hμ : ∀ x, 0 ≤ μ x) (t : ℕ) (x : State n) :
    0 ≤ evolve rate μ t x := by
  induction t generalizing x with
  | zero => exact hμ x
  | succ t ih => exact Finset.sum_nonneg (fun y _ =>
      mul_nonneg (ih y) (kernel_nonneg rate hr y x))

theorem evolve_mass {n : ℕ} (rate : State n → Fin n → ℝ)
    (μ : State n → ℝ) (hμ : ∑ x, μ x = 1) (t : ℕ) :
    ∑ x, evolve rate μ t x = 1 := by
  classical
  induction t with
  | zero => exact hμ
  | succ t ih =>
      simp only [evolve]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, kernel_sum, mul_one]
      exact ih

theorem evolve_hit_bad {n : ℕ} (rate : State n → Fin n → ℝ)
    (μ : State n → ℝ) (a : Quartet) (ha : a ≠ 0) (t : ℕ) :
    expect (evolve rate μ t) (hit a) = expect μ (hit a) := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [evolve_expect]
      simp_rw [kernel_hit_bad rate _ a ha]
      exact ih

theorem evolve_drift {n : ℕ} (rate : State n → Fin n → ℝ)
    (hr : ∀ x i, 0 ≤ rate x i ∧ rate x i ≤ 1) (δ : ℝ) (hδ1 : δ ≤ 1)
    (hδ : ∀ x, ¬mono x → ∀ i, δ ≤ rate x i)
    (μ : State n → ℝ) (hμ : ∀ x, 0 ≤ μ x) (t : ℕ) :
    expect (evolve rate μ t) unsettled ≤ (1-δ)^t * expect μ unsettled := by
  classical
  induction t with
  | zero => simp [evolve]
  | succ t ih =>
      rw [evolve_expect]
      calc
        _ ≤ ∑ x, evolve rate μ t x * ((1-δ)*unsettled x) := by
          exact Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
            (kernel_drift rate hr δ hδ x) (evolve_nonneg rate hr μ hμ t x))
        _ = (1-δ)*expect (evolve rate μ t) unsettled := by
          simp only [expect, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x hx
          ring
        _ ≤ (1-δ)*((1-δ)^t * expect μ unsettled) :=
          mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hδ1)
        _ = (1-δ)^(t+1)*expect μ unsettled := by ring

private theorem constant_inj {n : ℕ} (hn : 0 < n) (a b : Quartet) :
    ((fun _ : Fin n => a) = (fun _ => b)) ↔ a=b := by
  constructor
  · intro h; exact congrFun h ⟨0,hn⟩
  · rintro rfl; rfl

theorem state_partition {n : ℕ} (hn : 0 < n) (x : State n) :
    hit 0 x + hit 1 x + hit 2 x + mixed x = 1 := by
  classical
  by_cases hm : mono x
  · obtain ⟨a,rfl⟩ := hm
    have hmono (b : Quartet) : mono (fun _ : Fin n => b) := ⟨b,rfl⟩
    fin_cases a <;> norm_num [hit, mixed, hmono, constant_inj hn]
  · have h0 : x ≠ (fun _ => 0) := fun h => hm ⟨0,h⟩
    have h1 : x ≠ (fun _ => 1) := fun h => hm ⟨1,h⟩
    have h2 : x ≠ (fun _ => 2) := fun h => hm ⟨2,h⟩
    simp [hit, mixed, hm, h0, h1, h2]

theorem mixed_mass_bound {n : ℕ} (rate : State n → Fin n → ℝ)
    (hr : ∀ x i, 0 ≤ rate x i ∧ rate x i ≤ 1) (δ : ℝ) (hδ1 : δ ≤ 1)
    (hδ : ∀ x, ¬mono x → ∀ i, δ ≤ rate x i)
    (μ : State n → ℝ) (hμ : ∀ x, 0 ≤ μ x) (t : ℕ) :
    0 ≤ expect (evolve rate μ t) mixed ∧
    expect (evolve rate μ t) mixed ≤ (1-δ)^t * expect μ unsettled := by
  constructor
  · apply Finset.sum_nonneg
    intro x hx
    apply mul_nonneg (evolve_nonneg rate hr μ hμ t x)
    unfold mixed
    split_ifs <;> norm_num
  · exact (Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
      (mixed_le_unsettled x) (evolve_nonneg rate hr μ hμ t x))).trans
      (evolve_drift rate hr δ hδ1 hδ μ hμ t)

theorem absorption_limit {n : ℕ} (hn : 0 < n) (rate : State n → Fin n → ℝ)
    (hr : ∀ x i, 0 ≤ rate x i ∧ rate x i ≤ 1)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδ : ∀ x, ¬mono x → ∀ i, δ ≤ rate x i)
    (μ : State n → ℝ) (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1) :
    Tendsto (fun t => expect (evolve rate μ t) (hit 0)) atTop
      (𝓝 (1 - expect μ (hit 1) - expect μ (hit 2))) := by
  classical
  have hmixed : Tendsto (fun t => expect (evolve rate μ t) mixed) atTop (𝓝 0) := by
    apply squeeze_zero
      (fun t => (mixed_mass_bound rate hr δ hδ1 hδ μ hμ0 t).1)
      (fun t => (mixed_mass_bound rate hr δ hδ1 hδ μ hμ0 t).2)
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (sub_nonneg.mpr hδ1) (by linarith : 1-δ < 1)).mul_const (expect μ unsettled)
  have heq (t : ℕ) : expect (evolve rate μ t) (hit 0) =
      1-expect μ (hit 1)-expect μ (hit 2)-expect (evolve rate μ t) mixed := by
    have hp : expect (evolve rate μ t) (hit 0) + expect (evolve rate μ t) (hit 1) +
        expect (evolve rate μ t) (hit 2) + expect (evolve rate μ t) mixed = 1 := by
      calc
        _ = expect (evolve rate μ t)
          (fun x => hit 0 x+hit 1 x+hit 2 x+mixed x) := by
            simp [expect, mul_add, Finset.sum_add_distrib]
        _ = 1 := by
          simp only [state_partition hn, expect, mul_one]
          exact evolve_mass rate μ hμ1 t
    rw [evolve_hit_bad rate μ 1 (by decide), evolve_hit_bad rate μ 2 (by decide)] at hp
    linarith
  simp_rw [heq]
  simpa using
    (tendsto_const_nhds : Tendsto
      (fun _ : ℕ => 1-expect μ (hit 1)-expect μ (hit 2)) atTop
      (𝓝 (1-expect μ (hit 1)-expect μ (hit 2)))).sub hmixed

theorem iid_nonneg {n : ℕ} (q : Quartet → ℝ) (hq : ∀ a, 0 ≤ q a) (x : State n) :
    0 ≤ iid q x := Finset.prod_nonneg (fun i _ => hq (x i))

theorem iid_mass {n : ℕ} (q : Quartet → ℝ) (hq : ∑ a, q a = 1) :
    ∑ x : State n, iid q x = 1 := by
  unfold iid
  rw [← Fintype.prod_sum]
  simp [hq]

theorem iid_hit {n : ℕ} (q : Quartet → ℝ) (a : Quartet) :
    expect (iid (n:=n) q) (hit a) = q a ^ n := by
  classical
  simp [expect, hit, iid, mul_ite]

theorem terminal_from_kernel {n : ℕ} (hn : 0 < n)
    (rate : State n → Fin n → ℝ) (hr : ∀ x i, 0 ≤ rate x i ∧ rate x i ≤ 1)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδ : ∀ x, ¬mono x → ∀ i, δ ≤ rate x i)
    (q : Quartet → ℝ) (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1) (a : Quartet) :
    Tendsto (fun t => expect (evolve rate (iid q) t) (hit a)) atTop
      (𝓝 (terminal q n a)) := by
  by_cases ha : a=0
  · subst a
    simpa [terminal, iid_hit] using absorption_limit hn rate hr δ hδ0 hδ1 hδ
      (iid q) (iid_nonneg q hq0) (iid_mass q hq1)
  · simp_rw [evolve_hit_bad rate (iid q) a ha, iid_hit]
    simpa [terminal, ha] using (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => q a ^ n) atTop (𝓝 (q a ^ n)))

end ConsensusPosterior
