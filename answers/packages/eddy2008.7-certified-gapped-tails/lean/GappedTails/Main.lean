import GappedTails.Defs

set_option autoImplicit false

namespace GappedTails

open scoped BigOperators

theorem lattice_language {b : ℚ} (hb : 1 < b) (k : List ℤ) (C θ : ℚ)
    (hC : 0 < C) :
    ((k.map (fun e => b ^ e)).prod / C ≥ θ) ↔ b ^ k.sum ≥ C * θ := by
  have hb0 : b ≠ 0 := by linarith
  have hk : (k.map (fun e => b ^ e)).prod = b ^ k.sum := by
    induction k with
    | nil => simp
    | cons e xs ih => simp [ih, zpow_add₀ hb0]
  rw [hk, ge_iff_le, le_div_iff₀ hC, mul_comm]

theorem binary_null_encoding {A : Type} [Fintype A] {B L : ℕ}
    (decode : Fin B → A) (event : (Fin L → A) → Prop) :
    (acceptingCount (fun w : Fin L → Fin B => event (decode ∘ w)) : ℝ) =
      wordMass (fun w : Fin L → A => ∏ i : Fin L,
        (acceptingCount (fun c : Fin B => decode c = w i) : ℝ)) event := by
  classical
  have cnt {W : Type} [Fintype W] (p : W → Prop) :
      (acceptingCount p : ℝ) = ∑ w, if p w then 1 else 0 := by
    simp [acceptingCount, Finset.sum_boole]
  rw [cnt, ← Finset.sum_fiberwise Finset.univ (fun w : Fin L → Fin B => decode ∘ w)]
  unfold wordMass
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_filter]
  split_ifs with h
  · simp_rw [cnt]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.prod_boole]
    simp only [Finset.mem_univ, forall_true_left]
    by_cases he : decode ∘ x = w
    · simp [he, show ∀ i, decode (x i) = w i from fun i => congrFun he i, h]
    · simp [he, show ¬ ∀ i, decode (x i) = w i from fun hh => he (funext hh)]
  · apply Finset.sum_eq_zero
    intro x _
    by_cases he : decode ∘ x = w <;> simp [he, h]

theorem rounding_path {q : ℕ} (hq : 0 < q) (xs : List ℝ) (positive : ∀ x ∈ xs, 0 < x) :
    exactSum xs - (xs.length : ℝ)/q ≤ lowerSum q xs ∧ lowerSum q xs ≤ exactSum xs ∧
    exactSum xs ≤ upperSum q xs ∧ upperSum q xs ≤ exactSum xs + (xs.length : ℝ)/q := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  induction xs with
  | nil => simp [exactSum, lowerSum, upperSum]
  | cons x xs ih =>
    obtain ⟨a,b,c,d⟩ := ih (by simpa using (List.forall_mem_cons.mp positive).2)
    have h₁ := (div_le_iff₀ hqr).2 (show (⌊(q : ℝ)*log₂ x⌋ : ℝ) ≤ log₂ x*q by
      rw [mul_comm (log₂ x)]
      exact Int.floor_le _)
    have h₂ : log₂ x - 1/q ≤ (⌊(q : ℝ)*log₂ x⌋ : ℝ) / q := by
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hqr, mul_comm]
      exact (Int.lt_floor_add_one _).le
    have h₃ : log₂ x ≤ (⌈(q : ℝ)*log₂ x⌉ : ℝ)/q := by
      rw [le_div_iff₀ hqr, mul_comm]
      exact Int.le_ceil _
    have h₄ : (⌈(q : ℝ)*log₂ x⌉ : ℝ)/q ≤ log₂ x + 1/q := by
      rw [div_le_iff₀ hqr, add_mul, div_mul_cancel₀ _ hqr.ne', mul_comm]
      exact (Int.ceil_lt_add_one _).le
    simp only [exactSum, lowerSum, upperSum, List.map_cons, List.sum_cons, List.length_cons,
      Int.cast_add, Nat.cast_add, Nat.cast_one, add_div] at *
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem rounding_tail {W P : Type} [Fintype W] [Fintype P] (r : W → ℝ)
    (q D : ℕ) (hq : 0 < q) (hr : ∀ w, 0 ≤ r w)
    (eligible : W → P → Prop) (factors : W → P → List ℝ) (s : ℝ)
    (h : ∀ w p, eligible w p → (factors w p).length ≤ D ∧ ∀ x ∈ factors w p, 0 < x) :
    let p (f : List ℝ → ℝ) (t : ℝ) :=
      wordMass r (fun w => ∃ j, eligible w j ∧ t ≤ f (factors w j))
    p exactSum (s+(D : ℝ)/q) ≤ p (lowerSum q) s ∧ p (lowerSum q) s ≤ p exactSum s ∧
      p exactSum s ≤ p (upperSum q) s ∧ p (upperSum q) s ≤ p exactSum (s-(D : ℝ)/q) := by
  classical
  have mono (E F : W → Prop) (hEF : ∀ w, E w → F w) : wordMass r E ≤ wordMass r F := by
    unfold wordMass
    refine Finset.sum_le_sum fun w _ => ?_
    split_ifs with he hf <;> first | exact le_rfl | exact hr w | exact (hf (hEF w he)).elim
  have len (w j) (hw : eligible w j) :
      ((factors w j).length : ℝ) / q ≤ (D : ℝ) / q :=
    div_le_div_of_nonneg_right (by exact_mod_cast (h w j hw).1) (by positivity)
  refine ⟨mono _ _ ?_, mono _ _ ?_, mono _ _ ?_, mono _ _ ?_⟩
  all_goals
    rintro w ⟨j, hj, ht⟩
    refine ⟨j, hj, ?_⟩
    obtain ⟨ha,hb,hc,hd⟩ := rounding_path hq _ (h w j hj).2
    linarith [len w j hj]

private theorem count_pos {W P : Type} [Fintype W] [Fintype P]
    (H : PathLaw W P) (θ : ℝ) (w : W) :
    0 < witnessCount H θ w ↔ ∃ j, θ ≤ odds H w j := by
  simp [witnessCount, Finset.card_pos, Finset.Nonempty]

theorem normalized_incidence {W P : Type} [Fintype W] [Fintype P] (H : PathLaw W P)
    {θ Zmax : ℝ} (hθ : 0 < θ) (envelope : ∀ w, forward H w ≤ Zmax) :
    incidences H θ ≤ 1/θ ∧
    (incidences H θ = 0 ↔ tail H θ = 0) ∧
    ∀ w, (witnessCount H θ w : ℝ) ≤ Zmax/θ := by
  classical
  have hf (w : W) : (witnessCount H θ w : ℝ) * θ ≤ forward H w := by
    let S := Finset.univ.filter (fun j => θ ≤ odds H w j)
    calc
      _ = ∑ _j ∈ S, θ := by simp [S, witnessCount]
      _ ≤ ∑ j ∈ S, odds H w j :=
        Finset.sum_le_sum fun _ hj => (Finset.mem_filter.mp hj).2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun j _ _ => div_nonneg (H.joint_nonnegative w j) (H.null_positive w).le)
  refine ⟨(le_div_iff₀ hθ).mpr ?_, ?_, fun w => (le_div_iff₀ hθ).mpr ((hf w).trans (envelope w))⟩
  · rw [incidences, Finset.sum_mul, ← H.joint_total]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left (hf w) (H.null_positive w).le).trans_eq ?_
    rw [forward, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_div_cancel₀ _ (H.null_positive w).ne'
  · unfold incidences tail nullMass
    rw [Finset.sum_eq_zero_iff_of_nonneg (by
      intro w _
      exact mul_nonneg (H.null_positive w).le (by positivity))]
    rw [Finset.sum_eq_zero_iff_of_nonneg (by
      intro w _
      split <;> first | exact le_rfl | exact (H.null_positive w).le)]
    refine forall_congr' fun w => forall_congr' fun _ => ?_
    by_cases he : ∃ j, θ ≤ odds H w j
    · simp [he, (H.null_positive w).ne', ((count_pos H θ w).mpr he).ne']
    · have hz : witnessCount H θ w = 0 := Nat.eq_zero_of_not_pos (mt (count_pos H θ w).mp he)
      simp [he,hz]

theorem importance_identity {W P : Type} [Fintype W] [Fintype P] (H : PathLaw W P)
    {θ : ℝ} (_hθ : 0 < θ) (nonzero : 0 < incidences H θ) :
    (∑ w, proposal H θ w) = 1 ∧
    (∑ w, proposal H θ w * estimate H θ w) = tail H θ ∧
    (∑ w, proposal H θ w * estimate H θ w ^ 2) ≤ incidences H θ * tail H θ := by
  classical
  have point (w : W) :
      proposal H θ w * estimate H θ w =
        if ∃ j, θ ≤ odds H w j then H.null w else 0 := by
    split
    next h =>
      have hp : (witnessCount H θ w : ℝ) ≠ 0 := by
        exact_mod_cast ((count_pos H θ w).mpr h).ne'
      unfold proposal estimate
      field_simp
    next h =>
      have hz := Nat.eq_zero_of_not_pos (mt (count_pos H θ w).mp h)
      simp [proposal,hz]
  have mean : (∑ w, proposal H θ w * estimate H θ w) = tail H θ := by
    unfold tail nullMass
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases he : ∃ j, θ ≤ odds H w j <;> simp [he, point]
  refine ⟨?_, mean, ?_⟩
  · unfold proposal
    rw [← Finset.sum_div]
    exact div_self nonzero.ne'
  · rw [← mean, Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    have hle : estimate H θ w ≤ incidences H θ := by
      unfold estimate
      by_cases hc : witnessCount H θ w = 0
      · simpa [hc] using nonzero.le
      · exact div_le_self nonzero.le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hc)
    rw [sq, ← mul_assoc, mul_comm (incidences H θ)]
    apply mul_le_mul_of_nonneg_left hle
    rw [point]
    split <;> first | exact le_rfl | exact (H.null_positive w).le

theorem exact_thinning {W P : Type} [Fintype W] [Fintype P] (H : PathLaw W P)
    {θ : ℝ} (_hθ : 0 < θ) (nonzero : 0 < incidences H θ) (event : W → Prop)
    (subevent : ∀ w, event w → 0 < witnessCount H θ w) :
    wordMass (fun w => proposal H θ w / (witnessCount H θ w : ℝ)) event =
      nullMass H event / incidences H θ := by
  classical
  unfold wordMass nullMass
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : event w
  · have hc : (witnessCount H θ w : ℝ) ≠ 0 := by exact_mod_cast (subevent w hw).ne'
    simp [hw, proposal]
    field_simp
  · simp [hw]

private theorem survival_pos {m : ℕ} (hm : 0 < m) :
    0 < 1 - retention (7*m) ∧ 1 - retention (7*m) ≤ 1 := by
  have h : (1 : ℚ) < ((7*m : ℕ) : ℚ) := by exact_mod_cast (show 1 < 7*m by omega)
  unfold retention
  exact ⟨sub_pos.mpr (by rw [div_lt_iff₀ (by positivity), one_mul]; exact h), sub_le_self _ (by positivity)⟩

private theorem local_total {n : ℕ} (c : Clause n) (η : ℚ) (x : Assignment n) :
    (∑ t : Local, localWeight η c x t) = 1 := by
  unfold localWeight
  rw [← Fintype.prod_sum (κ := fun _ : Fin 3 => Bool)
    (fun i b => channel η (x (c.positions i)) b)]
  apply Finset.prod_eq_one
  intro i _
  rw [Fintype.sum_bool]
  cases x (c.positions i) <;> simp [channel]

theorem clause_forward_identity {n m : ℕ} (hm : 0 < m) (F : Fin m → Clause n)
    (η : ℚ) (x : Assignment n) :
    coreOdds F η x = displayedOdds F η x := by
  classical
  have inner (c : Clause n) :
      (∑ t : Local, if t = c.forbidden then 0 else 8 * localWeight η c x t) =
      8 - 8 * localWeight η c x c.forbidden := by
    rw [eq_sub_iff_add_eq]
    conv_lhs => rhs; rw [← Fintype.sum_ite_eq' c.forbidden (fun t => 8 * localWeight η c x t)]
    rw [← Finset.sum_add_distrib]
    have h (t : Local) :
        (if t = c.forbidden then 0 else 8 * localWeight η c x t) +
        (if t = c.forbidden then 8 * localWeight η c x t else 0) =
          8 * localWeight η c x t := by split <;> simp
    simp_rw [h]
    rw [← Finset.mul_sum, local_total, mul_one]
  have hret : 0 < retention (7*m) := by unfold retention; positivity
  have hp := (survival_pos hm).1
  unfold coreOdds coreRaw displayedOdds oneLength
  simp_rw [inner]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  push_cast
  field_simp

private theorem local_bounds {m n : ℕ} (hm : 0 < m) (c : Clause n) (x : Assignment n) :
    0 ≤ localWeight (noise m) c x c.forbidden ∧
    (satisfies x c → localWeight (noise m) c x c.forbidden ≤ noise m) ∧
    (¬satisfies x c → 5/8 ≤ localWeight (noise m) c x c.forbidden) := by
  have hm' : (1 : ℚ) ≤ m := by exact_mod_cast hm
  have he : 0 ≤ noise m := by unfold noise; positivity
  have he' : noise m ≤ 1/8 := by
    unfold noise
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  let f := fun i => channel (noise m) (x (c.positions i)) (c.forbidden i)
  have hf (i) : 0 ≤ f i ∧ f i ≤ 1 := by
    unfold f channel
    split <;> constructor <;> linarith
  refine ⟨Finset.prod_nonneg fun i _ => (hf i).1, ?_, ?_⟩
  · intro h
    obtain ⟨j,hj⟩ : ∃ j, x (c.positions j) ≠ c.forbidden j := by
      by_contra! hneg
      exact h (funext hneg)
    change (∏ i, f i) ≤ noise m
    calc
      _ ≤ ∏ i, if j = i then noise m else 1 := by
        refine Finset.prod_le_prod₀ (fun i _ => (hf i).1) ?_
        intro i _
        by_cases hij : j = i
        · subst i; simp [f, channel, hj]
        · simpa [hij] using (hf i).2
      _ = noise m := by simp
  · intro h
    have eq : (fun i => x (c.positions i)) = c.forbidden := not_not.mp h
    have hconst (i) : f i = 1 - noise m := by
      have h' : x (c.positions i) = c.forbidden i := congrFun eq i
      simp [f, channel, h']
    change 5/8 ≤ ∏ i, f i
    simp_rw [hconst]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact le_trans (by norm_num : (5 : ℚ)/8 ≤ (7/8)^3)
      (pow_le_pow_left₀ (by norm_num) (by linarith) _)

theorem global_reduction {n m : ℕ} (hm : 0 < m) (F : Fin m → Clause n)
    (x : Assignment n) :
    (cutoff m ≤ coreOdds F (noise m) x ↔ modelTrue F x) ∧
    (1/(7*m : ℚ) ≤ |coreOdds F (noise m) x - cutoff m|) := by
  rw [clause_forward_identity hm, displayedOdds, cutoff]
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  let a := fun c : Fin m => localWeight (noise m) (F c) x (F c).forbidden
  by_cases h : modelTrue F x
  · have hu : (∑ c, a c) ≤ 1/8 := by
      calc
        _ ≤ ∑ _ : Fin m, noise m := Finset.sum_le_sum fun c _ =>
          (local_bounds hm (F c) x).2.1 (h c)
        _ = 1/8 := by simp [noise]; field_simp
    have hd : 1/(7*m : ℚ) ≤
        8/7 * (1 - (∑ c, a c) / m) - 8/7 * (1 - 1/(2*m)) := by
      field_simp
      linarith
    have hp : (0 : ℚ) < 1/(7*m) := by positivity
    exact ⟨iff_of_true (sub_nonneg.mp (hp.le.trans hd)) h, hd.trans (le_abs_self _)⟩
  · obtain ⟨c,hc⟩ := not_forall.mp h
    have hl : 5/8 ≤ ∑ j, a j :=
      (local_bounds hm (F c) x).2.2 hc |>.trans
        (Finset.single_le_sum (f := a) (fun j _ => (local_bounds hm (F j) x).1)
          (Finset.mem_univ c))
    have hd : 1/(7*m : ℚ) ≤
        -(8/7 * (1 - (∑ j, a j) / m) - 8/7 * (1 - 1/(2*m))) := by
      field_simp
      linarith
    have hp : (0 : ℚ) < 1/(7*m) := by positivity
    exact ⟨iff_of_false (not_le.mpr (sub_neg.mp (neg_pos.mp (hp.trans_le hd)))) h,
      hd.trans (neg_le_abs _)⟩

theorem glocal_reduction {n m : ℕ} (hm : 0 < m) (F : Fin m → Clause n)
    {p : ℚ} (h₀ : 0 < p) (h₁ : p < 1) (x : Assignment n) :
    let transformed := glocalTransform m (n+1) p
    (transformed (cutoff m) ≤ transformed (coreOdds F (noise m) x) ↔ modelTrue F x) ∧
    (1/(7*m*(n+2) : ℚ) ≤ |transformed (coreOdds F (noise m) x) - transformed (cutoff m)|) := by
  have ha := (survival_pos hm).1
  have hav := (survival_pos hm).2
  have hon : oneLength (7*m) = (1-retention (7*m))^(7*m-1) := by
    have hz : (((7*m : ℕ) : ℚ) * retention (7*m)) = 1 := by
      unfold retention
      field_simp
    rw [oneLength, hz, one_mul]
  have honpos : 0 < oneLength (7*m) := by rw [hon]; positivity
  have hno : noneLength (7*m) ≤ oneLength (7*m) := by
    have ht : 7*m-1+1 = 7*m := by omega
    rw [noneLength,hon]
    calc
      _ = (1-retention (7*m))^(7*m-1) * (1-retention (7*m)) := by rw [← pow_succ, ht]
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hav
  let A := flankZero m (n+1) p
  let B := flankOne m p
  have hA : 0 ≤ A := by unfold A flankZero noneLength; positivity
  have hB : 0 < B := by
    unfold B flankOne
    have : 0 < 1 - p := by linarith
    positivity
  have hAB : A ≤ ((n : ℚ)+1) * B := by
    unfold A B flankZero flankOne
    push_cast
    rw [mul_comm ((n : ℚ)+1), mul_right_comm ((1-p)^2) (oneLength _)]
    rw [mul_assoc (((1-p)^2) * ((n : ℚ)+1))]
    gcongr
    exact (mul_le_of_le_one_left (by unfold noneLength; positivity)
      (pow_le_one₀ h₀.le h₁.le)).trans hno
  have hden := add_pos_of_nonneg_of_pos hA hB
  have hfactor : 0 < B/(A+B) := div_pos hB hden
  have diff (x y : ℚ) :
      glocalTransform m (n+1) p x - glocalTransform m (n+1) p y =
        B/(A+B)*(x-y) := by
    change (A+B*x)/(A+B) - (A+B*y)/(A+B) = _
    rw [← sub_div]
    ring
  obtain ⟨hh,hgap⟩ := global_reduction hm F x
  dsimp only
  constructor
  · rw [← sub_nonneg, diff, mul_nonneg_iff_of_pos_left hfactor, sub_nonneg]
    exact hh
  · rw [diff, abs_mul, abs_of_pos hfactor]
    have lb : 1 / ((n : ℚ)+2) ≤ B/(A+B) := by
      rw [div_le_div_iff₀ (by positivity) hden]
      linarith
    calc
      _ = (1 / ((n : ℚ)+2)) * (1/(7*m : ℚ)) := by rw [div_mul_div_comm, one_mul, mul_comm ((n : ℚ)+2)]
      _ ≤ _ := mul_le_mul lb hgap (by positivity) hfactor.le

theorem conditioning_perturbation {C A C' A' e : ℝ}
    (cpos : 0 < C) (epos : 0 ≤ e) (small : e ≤ C/2)
    (a_nonneg : 0 ≤ A) (a_le : A ≤ C)
    (closeness : |C'-C| ≤ e) (closeness' : |A'-A| ≤ e) :
    |A'/C'-A/C| ≤ 4*e/C := by
  obtain ⟨hc1,hc2⟩ := abs_le.mp closeness
  obtain ⟨ha1,ha2⟩ := abs_le.mp closeness'
  have cp : 0 < C' := by linarith
  rw [div_sub_div _ _ cp.ne' cpos.ne', abs_div, abs_of_pos (mul_pos cp cpos)]
  rw [div_le_div_iff₀ (mul_pos cp cpos) cpos]
  have aux : |A' * C - C' * A| ≤ 2 * e * C := by
    rw [abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right ha1 cpos.le,
      mul_le_mul_of_nonneg_right ha2 cpos.le, mul_le_mul_of_nonneg_right hc1 a_nonneg,
      mul_le_mul_of_nonneg_right hc2 a_nonneg, mul_le_mul_of_nonneg_left a_le epos]
  calc
    _ ≤ 2 * e * C * C := mul_le_mul_of_nonneg_right aux cpos.le
    _ ≤ _ := by
      have hc : C ≤ 2 * C' := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hc (show 0 ≤ 2*e*C by positivity)]

end GappedTails
