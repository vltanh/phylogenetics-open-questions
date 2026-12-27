module

public import BalancedDeletion.Boundary

@[expose] public section
namespace BalancedDeletion

theorem factorable_nonlocal_family (e : ℝ) (hl : -1 < e) (hu : e < 1)
    (he : e ≠ 0) :
    Nonnegative (cycleRates e) ∧
    IsForwardSolution (cycleRates e) (iidLaw 3) ∧
    ¬ Local (cycleRates e) ∧
    (∀ S i, i ∈ S → outgoing (cycleRates e) (S.erase i) -
      outgoing (cycleRates e) S = -1) ∧
    (∀ t S, iidLaw 3 t S = noEvent 3 t *
      ∏ i ∈ Sᶜ, (iidLaw 3 t (Finset.univ.erase i) / noEvent 3 t)) := by
  exact ⟨cycle_nonnegative e hl.le hu.le, cycle_exact_factorization e,
    cycle_not_local e he, exit_increment _ (cycle_balanced e),
    factorization_from_isolated_histories⟩

theorem layout_code :
    (∀ x y : Layout, layoutLength x = layoutLength y → x = y) ∧
    (∀ n : Fin 12, 3 ≤ n.val → ∃ x : Layout, layoutLength x = n.val) ∧
    (∀ (r : Region) (b : Bool), layoutLength (none,r) =
      layoutLength (some b,r) + cutSize (some b) ∧
      layoutLength (r,none) = layoutLength (r,some b) + 3*cutSize (some b)) := by
  decide

theorem cut_unit (e : ℝ) (r : Region) : ∑ b, cutRate e r b = 1 := by
  rcases r with _|(_|_) <;> simp [cutRate] <;> ring

theorem cut_positive (e : ℝ) (hl : -1 < e) (hu : e < 1) (r : Region) (b : Bool) :
    0 < cutRate e r b ∧ 0 < cutRate (-e) r b := by
  rcases r with _|a <;> simp only [cutRate]
  · norm_num
  · split <;> constructor <;> linarith

theorem cut_nonlocal (e : ℝ) (he : e ≠ 0) : ¬ RateLocal e := by
  intro h
  have hd := h none (some false) false
  simp only [cutRate, ite_true] at hd
  exact he (by linarith)

theorem layout_increment (e : ℝ) (r : Region) (b : Bool) :
    layoutExit e (some b, r) - layoutExit e (none, r) = -1 ∧
    layoutExit e (r, some b) - layoutExit e (r, none) = -1 := by
  simp only [layoutExit, cut_unit]
  cases r <;> norm_num

theorem order_cancellation (e : ℝ) (i j : Bool) :
    cutRate e none i * cutRate (-e) (some i) j +
      cutRate (-e) none j * cutRate e (some j) i =
      2 * cutRate e none i * cutRate (-e) none j := by
  simp only [cutRate, eq_comm (a := i) (b := j)]
  split <;> ring

theorem region_deriv (e t : ℝ) (r a b : Region) :
    HasDerivAt (fun u => regionLaw e u r a b)
      (slotFlow e r (regionLaw e t r a) b) t := by
  have h : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_id' t).neg.exp
  rcases a with _|i <;> rcases b with _|j
  · exact h
  · simpa [slotFlow, regionLaw] using (h.const_sub 1).const_mul (cutRate e r j)
  · simpa [slotFlow, regionLaw] using (hasDerivAt_const t (0 : ℝ))
  · simpa [slotFlow, regionLaw] using
      (hasDerivAt_const t (if some j = some i then (1 : ℝ) else 0))

theorem layout_forward (e : ℝ) (x : Layout) : LayoutSolution e x (fun t => layoutLaw e t x) := by
  constructor
  · rintro ⟨a,b⟩
    rcases x with ⟨_|i,_|j⟩ <;> rcases a with _|a <;> rcases b with _|b <;>
      simp [layoutLaw, regionLaw, Prod.mk.injEq]
    split_ifs <;> simp_all
  · rintro ⟨a,b⟩ t
    have h := (region_deriv e t x.2 x.1 a).fun_mul (region_deriv (-e) t x.1 x.2 b)
    change HasDerivAt (fun u => regionLaw e u x.2 x.1 a * regionLaw (-e) u x.1 x.2 b)
      (layoutFlow e (layoutLaw e t x) (a,b)) t
    refine h.congr_deriv ?_
    rcases x with ⟨_|i,_|j⟩ <;> rcases a with _|a <;> rcases b with _|b <;>
      simp [slotFlow, layoutFlow, regionLaw, layoutLaw]
    all_goals try ring1
    all_goals try simp only [cutRate]
    all_goals split_ifs <;> subst_vars <;> first | ring1 | grind

theorem layout_unique (e : ℝ) (x : Layout) (p q : ℝ → Layout → ℝ)
    (hp : LayoutSolution e x p) (hq : LayoutSolution e x q) : p = q := by
  have step : ∀ (y : Layout) (a : ℝ),
      (∀ t, layoutFlow e (p t) y - layoutFlow e (q t) y = -a * (p t y - q t y)) →
      ∀ t, p t y = q t y := by
    intro y a h t
    apply sub_eq_zero.mp
    refine homogeneous_zero (fun u => p u y - q u y) a ?_ ?_ t
    · rw [hp.1, hq.1, sub_self]
    · intro u
      rw [← h]
      exact (hp.2 y u).sub (hq.2 y u)
  have h0 := step (none,none) 2 (by intro t; simp only [layoutFlow,slotFlow]; ring)
  have hL : ∀ i, ∀ t, p t (some i, none) = q t (some i, none) := by
    intro i
    apply step _ 1
    intro t
    simp only [layoutFlow, slotFlow, h0]
    ring
  have hR : ∀ j, ∀ t, p t (none, some j) = q t (none, some j) := by
    intro j
    apply step _ 1
    intro t
    simp only [layoutFlow, slotFlow, h0]
    ring
  funext t y
  rcases y with ⟨_|i,_|j⟩
  · exact h0 t
  · exact hR _ t
  · exact hL _ t
  · exact step _ 0 (by intro u; simp [layoutFlow, slotFlow, hL, hR]) t

theorem region_sum (e t : ℝ) (r a : Region) :
    ∑ b, regionLaw e t r a b = 1 := by
  cases a with
  | none =>
    rw [Fintype.sum_option]
    simp only [regionLaw, ← Finset.sum_mul, cut_unit]
    ring
  | some i =>
    simp [regionLaw]

theorem layout_normalized (e t : ℝ) (x : Layout) :
    ∑ y, layoutLaw e t x y = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [layoutLaw, ← Finset.mul_sum, region_sum, mul_one]

theorem region_nonneg (e t : ℝ) (hl : -1 < e) (hu : e < 1) (ht : 0 ≤ t)
    (r a b : Region) : 0 ≤ regionLaw e t r a b := by
  rcases a with _|i
  · rcases b with _|j
    · exact (Real.exp_pos _).le
    · exact mul_nonneg (cut_positive e hl hu r j).1.le
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
  · simp only [regionLaw]
    split <;> norm_num

theorem layout_nonneg (e t : ℝ) (hl : -1 < e) (hu : e < 1) (ht : 0 ≤ t)
    (x y : Layout) : 0 ≤ layoutLaw e t x y :=
  mul_nonneg (region_nonneg e t hl hu ht _ _ _)
    (region_nonneg (-e) t (by linarith) (by linarith) ht _ _ _)

theorem layout_diagonal (e t : ℝ) (x : Layout) :
    layoutLaw e t x x = Real.exp (-(layoutExit e x)*t) := by
  rcases x with ⟨_|i,_|j⟩ <;> simp only [layoutLaw, regionLaw, layoutExit, cut_unit]
  all_goals simp [← Real.exp_add]
  ring

theorem layout_factorization (e t : ℝ) (x y : Layout) :
    layoutLaw e t x y = layoutLaw e t x x *
      (layoutLaw e t x (y.1,x.2) / layoutLaw e t x x) *
      (layoutLaw e t x (x.1,y.2) / layoutLaw e t x x) := by
  have h : layoutLaw e t x x ≠ 0 := by rw [layout_diagonal]; exact Real.exp_ne_zero _
  field_simp
  unfold layoutLaw
  ring

theorem uniform_counterexample (e : ℝ) (hl : -1 < e) (hu : e < 1) (he : e ≠ 0) :
    ¬ RateLocal e ∧
    (∀ r b, 0 < cutRate e r b ∧ 0 < cutRate (-e) r b) ∧
    (∀ x, LayoutSolution e x (fun t => layoutLaw e t x)) ∧
    (∀ x p, LayoutSolution e x p → ∀ t y, p t y = p t x *
      (p t (y.1,x.2) / p t x) * (p t (x.1,y.2) / p t x)) := by
  refine ⟨cut_nonlocal e he, cut_positive e hl hu, layout_forward e, ?_⟩
  intro x p hp t y
  rw [layout_unique e x p _ hp (layout_forward e x)]
  exact layout_factorization e t x y


theorem alignment_product (e : ℝ) (x : Layout) (p : ℝ → Layout → ℝ)
    (hp : LayoutSolution e x p) (t : ℝ) (a b : ℕ) :
    alignmentLaw x (p t) a b = alignmentLaw x (p t) 0 0 *
      (alignmentLaw x (p t) a 0 / alignmentLaw x (p t) 0 0) *
      (alignmentLaw x (p t) 0 b / alignmentLaw x (p t) 0 0) := by
  rw [layout_unique e x p _ hp (layout_forward e x)]
  have la : destination 1 x.1 0 = some x.1 := rfl
  have lb : destination 3 x.2 0 = some x.2 := rfl
  cases ha : destination 1 x.1 a <;> cases hb : destination 3 x.2 b <;>
    simp only [alignmentLaw, la, lb, ha, hb, Prod.mk.eta, zero_div, mul_zero, zero_mul]
  exact layout_factorization e t x (_, _)

theorem double_deletion (e t : ℝ) (ht : 0 < t) (i j : Bool) :
    alignmentLaw (none,none) (layoutLaw e t (none,none))
      (cutSize (some i)) (3*cutSize (some j)) =
        (1-Real.exp (-t))^2/4 ∧ 0 < (1-Real.exp (-t))^2/4 := by
  constructor
  · cases i <;> cases j <;>
      norm_num [alignmentLaw, destination, cutSize, layoutLaw, regionLaw, cutRate] <;> ring
  · have h := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))
    positivity

theorem run_product (D : Finset Run) (u : Run → ℕ) (f : ℕ → ℝ)
    (h0 : f 0 = 1)
    (h : ∀ a ∈ D, ∀ b ∈ D, u a ≠ 0 → u b ≠ 0 → a = b) :
    f (∑ a ∈ D, u a) = ∏ a ∈ D, f (u a) := by
  by_cases hz : ∀ a ∈ D, u a = 0
  · rw [Finset.sum_eq_zero hz, h0]
    exact (Finset.prod_eq_one fun a ha => (congrArg f (hz a ha)).trans h0).symm
  push Not at hz
  obtain ⟨a, ha, hne⟩ := hz
  have hu : ∀ b ∈ D, b ≠ a → u b = 0 := by
    intro b hb hba
    by_contra hn
    exact hba (h b hb a ha hn hne)
  rw [Finset.sum_eq_single_of_mem a ha hu,
    Finset.prod_eq_single_of_mem a ha (fun b hb hba => (congrArg f (hu b hb hba)).trans h0)]

theorem mask_product (n : ℕ) (e : ℝ) (x : Layout) (p : ℝ → Layout → ℝ)
    (hp : LayoutSolution e x p) (t : ℝ) (D : Finset Run) (hd : DistinctEnds D) :
    maskLaw n x (p t) D = p t x * ∏ g ∈ D, (maskLaw n x (p t) {g} / p t x) := by
  classical
  have hn : p t x ≠ 0 := by
    rw [layout_unique e x p _ hp (layout_forward e x)]
    change layoutLaw e t x x ≠ 0
    rw [layout_diagonal]
    exact Real.exp_ne_zero _
  by_cases hs : ∀ g ∈ D, Positioned n g
  · have hu : ∀ a ∈ D, ∀ b ∈ D, leftRun n a ≠ 0 → leftRun n b ≠ 0 → a = b := by
      intro a ha b hb hu hv
      apply hd a ha b hb
      unfold leftRun at hu hv
      split at hu <;> split at hv <;> simp_all
    have hv : ∀ a ∈ D, ∀ b ∈ D, rightRun n a ≠ 0 → rightRun n b ≠ 0 → a = b := by
      intro a ha b hb hu hv
      apply hd a ha b hb
      unfold rightRun at hu hv
      split at hu <;> split at hv <;> simp_all
    let f := fun a => alignmentLaw x (p t) a 0 / p t x
    let r := fun b => alignmentLaw x (p t) 0 b / p t x
    have haa : alignmentLaw x (p t) 0 0 = p t x := rfl
    have hf : f 0 = 1 := div_self hn
    have hr : r 0 = 1 := div_self hn
    have hval : ∀ a b, alignmentLaw x (p t) a b = p t x * (f a * r b) := by
      intro a b
      have h := alignment_product e x p hp t a b
      rw [haa, mul_assoc] at h
      exact h
    unfold maskLaw
    rw [ite_eq_left hs, hval, run_product D _ f hf hu, run_product D _ r hr hv,
      ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl ?_
    intro g hg
    simp only [Finset.mem_singleton, forall_eq, hs g hg, ite_true, Finset.sum_singleton]
    rw [hval, mul_div_cancel_left₀ _ hn]
  · have h := hs
    push Not at h
    obtain ⟨a, ha, hbad⟩ := h
    have hz : maskLaw n x (p t) {a} / p t x = 0 := by simp [maskLaw, hbad]
    rw [Finset.prod_eq_zero ha hz, mul_zero, maskLaw, ite_eq_right hs]

theorem inert_layout (e t : ℝ) (n : ℕ) (hn : n < 3 ∨ 11 < n) (D : Finset Run) :
    maskLaw n (some false,some false) (layoutLaw e t (some false,some false)) D =
      if D = ∅ then 1 else 0 := by
  have hb : ∀ g, ¬Positioned n g := by
    intro g h
    have := h.1
    have := h.2.1
    omega
  by_cases h : D = ∅
  · subst D
    simp [maskLaw, alignmentLaw, destination, layoutLaw, regionLaw]
  · obtain ⟨a, ha⟩ := Finset.ne_empty_iff_nonempty.mp h
    rw [ite_eq_right h, maskLaw, ite_eq_right (fun hv => hb a (hv a ha))]

end BalancedDeletion
