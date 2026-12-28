import EndErosion.Defs

set_option autoImplicit false

open scoped BigOperators Matrix.Norms.Operator
open MeasureTheory Classical

namespace EndErosion

theorem transition_eq_exp {S : Type} [Fintype S] [DecidableEq S]
    (Q : Matrix S S ℝ) (t : ℝ) : transition Q t = NormedSpace.exp (t • Q) := by
  rw [NormedSpace.exp_eq_tsum ℝ]
  simp [transition, one_div]

private theorem continuous_transition {S : Type} [Fintype S] [DecidableEq S]
    (Q : Matrix S S ℝ) : Continuous (transition Q) := by
  have heq : transition Q = fun t => NormedSpace.exp (t • Q) := funext (transition_eq_exp Q)
  rw [heq]
  exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

theorem transition_comp {S : Type} [Fintype S] [DecidableEq S]
    (Q : Matrix S S ℝ) (s t : ℝ) :
    transition Q (s + t) = transition Q s * transition Q t := by
  simp_rw [transition_eq_exp]
  rw [add_smul, Matrix.exp_add_of_commute]
  exact (Commute.refl Q).smul_left s |>.smul_right t

private theorem transition_apply_series {S : Type} [Fintype S] [DecidableEq S]
    (Q : Matrix S S ℝ) (t : ℝ) (i j : S) :
    transition Q t i j =
      ∑' k : ℕ, ((k.factorial : ℝ)⁻¹) * ((t • Q) ^ k) i j := by
  have h : Summable (fun k : ℕ => fun a b : S =>
      ((k.factorial : ℝ)⁻¹) * ((t • Q) ^ k) a b) :=
    NormedSpace.expSeries_summable' (𝕂 := ℝ) (t • Q)
  simp only [transition, one_div]
  change (∑' k : ℕ, fun a b : S => ((k.factorial : ℝ)⁻¹) * ((t • Q) ^ k) a b) i j = _
  exact (Pi.hasSum.1 (Pi.hasSum.1 h.hasSum i) j).tsum_eq.symm

private theorem transition_entry_summable {S : Type} [Fintype S] [DecidableEq S]
    (Q : Matrix S S ℝ) (t : ℝ) (i j : S) :
    Summable (fun k : ℕ => ((k.factorial : ℝ)⁻¹) * ((t • Q) ^ k) i j) := by
  have h : Summable (fun k : ℕ => fun a b : S =>
      ((k.factorial : ℝ)⁻¹) * ((t • Q) ^ k) a b) :=
    NormedSpace.expSeries_summable' (𝕂 := ℝ) (t • Q)
  exact ⟨_, Pi.hasSum.1 (Pi.hasSum.1 h.hasSum i) j⟩

private theorem transition_nonneg_of_nonneg {S : Type} [Fintype S] [DecidableEq S]
    (Q : Matrix S S ℝ) (hQ : ∀ i j, 0 ≤ Q i j) (t : ℝ) (ht : 0 ≤ t)
    (i j : S) : 0 ≤ transition Q t i j := by
  have hpow (k : ℕ) (i j : S) : 0 ≤ ((t • Q) ^ k) i j := by
    induction k generalizing i j with
    | zero => by_cases hij : i = j <;> simp [hij]
    | succ k ih =>
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) (mul_nonneg ht (hQ l j))
  rw [transition_apply_series]
  exact tsum_nonneg fun k => mul_nonneg (by positivity) (hpow k i j)

private theorem transition_nonneg {S : Type} [Fintype S] [DecidableEq S]
    (Q : Matrix S S ℝ) (hQ : IsGenerator Q) (t : ℝ) (ht : 0 ≤ t)
    (i j : S) : 0 ≤ transition Q t i j := by
  let c := ∑ a, |Q a a|
  let R := Q + c • (1 : Matrix S S ℝ)
  have hR (i j : S) : 0 ≤ R i j := by
    by_cases hij : i = j
    · subst j
      have hle : |Q i i| ≤ c :=
        Finset.single_le_sum (f := fun a => |Q a a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      change 0 ≤ Q i i + (c • (1 : Matrix S S ℝ)) i i
      rw [Matrix.smul_one_eq_diagonal, Matrix.diagonal_apply_eq]
      linarith [neg_abs_le (Q i i)]
    · change 0 ≤ Q i j + (c • (1 : Matrix S S ℝ)) i j
      simpa [Matrix.smul_apply, hij] using hQ.1 i j hij
  have hreconstruct : t • Q = (-(t * c)) • (1 : Matrix S S ℝ) + t • R := by
    simp only [R, smul_add, smul_smul, neg_smul]
    abel
  have hc : Commute ((-(t * c)) • (1 : Matrix S S ℝ)) (t • R) :=
    (Commute.one_left (t • R)).smul_left _
  have he : NormedSpace.exp ((-(t * c)) • (1 : Matrix S S ℝ)) =
      Real.exp (-(t*c)) • (1 : Matrix S S ℝ) := by
    simp only [Matrix.smul_one_eq_diagonal, Matrix.exp_diagonal, Real.exp_eq_exp_ℝ,
      Pi.exp_def]
  rw [transition_eq_exp, hreconstruct, Matrix.exp_add_of_commute _ _ hc, he,
    ← transition_eq_exp, smul_mul_assoc, one_mul]
  exact mul_nonneg (Real.exp_pos _).le (transition_nonneg_of_nonneg R hR t ht i j)

theorem transition_semigroup {S : Type} [Fintype S] [DecidableEq S]
    (Q : Matrix S S ℝ) (hQ : IsGenerator Q) (s t : ℝ) (hs : 0 ≤ s) (_ht : 0 ≤ t) :
    (∀ i, Stochastic (transition Q s i)) ∧
    transition Q (s + t) = transition Q s * transition Q t := by
  refine ⟨fun i => ⟨transition_nonneg Q hQ s hs i, ?_⟩, transition_comp Q s t⟩
  have hrow (i : S) : ∑ j, (s • Q) i j = 0 := by
    simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hQ.2 i, mul_zero]
  have hpow (k : ℕ) : ∑ j, ((s • Q) ^ (k+1)) i j = 0 := by
    simp only [pow_succ, Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hrow, mul_zero, Finset.sum_const_zero]
  simp_rw [transition_apply_series]
  rw [← Summable.tsum_finsetSum (fun j _ => transition_entry_summable Q s i j),
    tsum_eq_single 0]
  · simp [Matrix.one_apply]
  · intro k hk
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [← Finset.mul_sum, hpow, mul_zero]

theorem erosion_no_return {A : Type} [Fintype A] (b : Template A)
    (t : ℝ) (_ht : 0 ≤ t) (I J : Interval b.len)
    (h : transition b.erosion t I J ≠ 0) : J.val ⊆ I.val := by
  by_contra hn
  apply h
  have hpow (k : ℕ) (I J : Interval b.len) (hn : ¬ J.val ⊆ I.val) :
      ((t • b.erosion) ^ k) I J = 0 := by
    induction k generalizing I J with
    | zero =>
      have hne : I ≠ J := fun e => hn (e ▸ Finset.Subset.refl _)
      simp [hne]
    | succ k ih =>
      rw [pow_succ, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro K _
      by_cases hKI : K.val ⊆ I.val
      · have hJK : ¬ J.val ⊆ K.val := fun s => hn (s.trans hKI)
        have hne : K ≠ J := fun e => hJK (e ▸ Finset.Subset.refl _)
        have hs : ¬ TrimsOneEnd K J := fun he => hJK he.1.subset
        simp [b.erosion_support K J hne hs]
      · simp [ih I K hKI]
  rw [transition_apply_series]
  simp [hpow _ I J hn]

theorem mark_impossible_outside_subtree {A V : Type} [Fintype A] [Nonempty A]
    [Fintype V] {r : ℕ} (T : Tree V r) (b : Template A) (v : V)
    (eta : Interval b.len → ℝ) (Y : Mark A r)
    (h : ∃ i, ¬ Below T v (T.leaf i) ∧ Y i ≠ []) :
    oneBlockMass T b v eta Y = 0 := by
  obtain ⟨i, hi, hy⟩ := h
  unfold oneBlockMass
  apply Finset.sum_eq_zero
  intro I _
  apply Finset.sum_eq_zero
  intro C _
  apply ite_eq_right
  intro hY
  apply hy
  rw [← hY]
  simp [blockReadout, hi]

theorem ordered_visible_likelihood {W : Type} (w : W → ℝ) (visible hidden : ℝ)
    (ys : List W) (_hv : 0 ≤ visible) (_hh : 0 ≤ hidden) :
    thinnedListMass w visible hidden ys = listMass w visible ys := by
  unfold thinnedListMass listMass
  set n := ys.length
  have hfactor (j : ℕ) :
      ((n + j).choose j : ℝ) * (j.factorial : ℝ) * (n.factorial : ℝ) =
        ((n + j).factorial : ℝ) := by
    exact_mod_cast (by
      simpa only [Nat.add_sub_cancel] using
        (Nat.choose_mul_factorial_mul_factorial (n := n+j) (k := j) (by omega)))
  have hne (j : ℕ) : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  calc
    _ = ∑' j : ℕ, (Real.exp (-(visible + hidden)) * (ys.map w).prod /
        (n.factorial : ℝ)) * (hidden ^ j / (j.factorial : ℝ)) := by
      congr 1
      funext j
      rw [← hfactor]
      have hc : ((n + j).choose j : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_ne_zero (by omega : j ≤ n + j))
      field_simp [hne, hc]
    _ = _ := by
      rw [tsum_mul_left, ← congrFun NormedSpace.exp_eq_tsum_div hidden,
        ← Real.exp_eq_exp_ℝ]
      calc
        _ = Real.exp (-(visible + hidden)) * Real.exp hidden *
            (ys.map w).prod / (n.factorial : ℝ) := by ring
        _ = _ := by rw [← Real.exp_add]; ring_nf

theorem occupation_subdivision {S : Type} [Fintype S] [DecidableEq S]
    (Q : Matrix S S ℝ) (_hQ : IsGenerator Q)
    (s t : ℝ) (_hs : 0 ≤ s) (_ht : 0 ≤ t) :
    integratedKernel Q (s + t) =
      integratedKernel Q t + integratedKernel Q s * transition Q t := by
  ext i j
  have h (a b : ℝ) :
      IntervalIntegrable (fun u => transition Q u i j) volume a b :=
    ((continuous_transition Q).matrix_elem i j).intervalIntegrable a b
  change (∫ u in (0 : ℝ)..s+t, transition Q u i j) =
    (∫ u in (0 : ℝ)..t, transition Q u i j) +
    (integratedKernel Q s * transition Q t) i j
  rw [← intervalIntegral.integral_add_adjacent_intervals (h 0 t) (h t (s+t))]
  congr 1
  calc
    _ = ∫ u in (0 : ℝ)..s, transition Q (u+t) i j := by
      simpa only [zero_add] using
        (intervalIntegral.integral_comp_add_right
          (a := 0) (b := s) (fun u => transition Q u i j) t).symm
    _ = ∫ u in (0 : ℝ)..s, ∑ k, transition Q u i k * transition Q t k j := by
      simp only [transition_comp, Matrix.mul_apply]
    _ = _ := by
      rw [intervalIntegral.integral_finsetSum
        (f := fun k u => transition Q u i k * transition Q t k j)
        (fun k _ => (((continuous_transition Q).matrix_elem i k).mul
          continuous_const).intervalIntegrable _ _)]
      simp only [intervalIntegral.integral_mul_const, Matrix.mul_apply, integratedKernel]

private theorem oneBlockMass_scale {A V : Type} [Fintype A] [Nonempty A] [Fintype V]
    {r : ℕ} (T : Tree V r) (b : Template A) (v : V)
    (eta : Interval b.len → ℝ) (Y : Mark A r) :
    oneBlockMass T b v eta Y =
      ∑ I : V → Interval b.len, eta (I v) *
        ∑ C : Fin b.len → V → A,
          if blockReadout T v I C = Y then
            intervalTreeMass T b v (fun _ => 1) I * ∏ j, siteTreeMass T b v j (C j)
          else 0 := by
  unfold oneBlockMass
  apply Finset.sum_congr rfl
  intro I _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro C _
  unfold intervalTreeMass
  split_ifs <;> simp [mul_assoc]

theorem integrated_origin_mass {A V : Type} [Fintype A] [Nonempty A] [Fintype V]
    {r : ℕ} (T : Tree V r) (b : Template A) (v : V) (Y : Mark A r)
    (t : ℝ) (_ht : 0 ≤ t) :
    oneBlockMass T b v (integratedKernel b.erosion t (fullInterval b.len)) Y =
      ∫ s in (0 : ℝ)..t,
        oneBlockMass T b v (transition b.erosion s (fullInterval b.len)) Y := by
  simp_rw [oneBlockMass_scale]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [intervalIntegral.integral_mul_const, integratedKernel]
  · intro I _
    exact (((continuous_transition b.erosion).matrix_elem (fullInterval b.len) (I v)).mul
      continuous_const).intervalIntegrable _ _

private theorem interval_eq_of_min_card {d : ℕ} (I J : Interval d)
    (hi : I.val.Nonempty) (hj : J.val.Nonempty)
    (hm : I.val.min' hi = J.val.min' hj) (hc : I.val.card = J.val.card) : I = J := by
  have subset_of_endpoints (K H : Interval d) (hk : K.val.Nonempty) (hh : H.val.Nonempty)
      (hmin : H.val.min' hh ≤ K.val.min' hk) (hmax : K.val.max' hk ≤ H.val.max' hh) :
      K.val ⊆ H.val := by
    intro x hx
    exact H.property _ _ _ (H.val.min'_mem hh) (H.val.max'_mem hh)
      (hmin.trans (K.val.min'_le _ hx)) ((K.val.le_max' _ hx).trans hmax)
  apply Subtype.ext
  rcases le_total (I.val.max' hi) (J.val.max' hj) with h | h
  · exact Finset.eq_of_subset_of_card_le
      (subset_of_endpoints I J hi hj hm.ge h) hc.ge
  · exact (Finset.eq_of_subset_of_card_le
      (subset_of_endpoints J I hj hi hm.le h) hc.le).symm

theorem interval_assignment_bound {A V : Type} [Fintype A] {r L : ℕ}
    (T : Tree V r) (b : Template A) (v : V) (Y : Mark A r) (hL : b.len ≤ L) :
    ((Finset.univ : Finset (Fin r → Interval b.len)).filter
      (fun J => Fits T v Y J)).card ≤ L ^ r := by
  let encode (J : Fin r → Interval b.len) (i : Fin r) : Fin b.len :=
    if h : (J i).val.Nonempty then (J i).val.min' h else ⟨0, b.positive_len⟩
  have henc : Set.InjOn encode
      ↑((Finset.univ : Finset (Fin r → Interval b.len)).filter (fun J => Fits T v Y J)) := by
    intro I hi J hj he
    have hfI : Fits T v Y I := (Finset.mem_filter.mp hi).2
    have hfJ : Fits T v Y J := (Finset.mem_filter.mp hj).2
    funext i
    have hcard : (I i).val.card = (J i).val.card := (hfI.2 i).trans (hfJ.2 i).symm
    by_cases hI : (I i).val.Nonempty
    · have hJ : (J i).val.Nonempty :=
        Finset.card_pos.mp (hcard ▸ Finset.card_pos.mpr hI)
      have hmin : (I i).val.min' hI = (J i).val.min' hJ := by
        simpa only [encode, dite_eq_left hI, dite_eq_left hJ] using congrFun he i
      exact interval_eq_of_min_card (I i) (J i) hI hJ hmin hcard
    · have hi0 : (I i).val = ∅ := Finset.not_nonempty_iff_eq_empty.mp hI
      have hj0 : (J i).val = ∅ := Finset.card_eq_zero.mp (by simpa [hi0] using hcard.symm)
      exact Subtype.ext (hi0.trans hj0.symm)
  calc
    _ ≤ (Finset.univ : Finset (Fin r → Fin b.len)).card :=
      Finset.card_le_card_of_injOn encode (fun _ _ => Finset.mem_univ _) henc
    _ = b.len ^ r := by simp
    _ ≤ L ^ r := Nat.pow_le_pow_left hL _

private theorem map_eq_of_zip_iff {A B : Type} (f : A → B)
    (xs : List A) (ys : List B) :
    xs.map f = ys ↔ xs.length = ys.length ∧ ∀ a b, (a,b) ∈ xs.zip ys → f a = b := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp
  | cons a xs ih =>
    cases ys with
    | nil => simp
    | cons b ys =>
      rw [List.map_cons, List.cons.injEq, ih, List.zip_cons_cons]
      simp only [List.length_cons, Nat.succ_inj]
      constructor
      · rintro ⟨hab, hl, hzip⟩
        exact ⟨hl, fun a' b' hp => (List.mem_cons.mp hp).elim
          (fun h => by cases h; exact hab) (hzip a' b')⟩
      · rintro ⟨hl, hzip⟩
        exact ⟨hzip a b (List.mem_cons_self ..), hl,
          fun a' b' hp => hzip a' b' (List.mem_cons_of_mem _ hp)⟩

private theorem readout_iff {A V : Type} {r d : ℕ} (T : Tree V r) (v : V)
    (I : V → Interval d) (C : Fin d → V → A) (Y : Mark A r)
    (hI : ∀ u, ¬ Below T v u → I u = emptyInterval d) :
    blockReadout T v I C = Y ↔ (Fits T v Y (fun i => I (T.leaf i)) ∧
      ∀ j i a, (j,a) ∈ (intervalOffsets (I (T.leaf i))).zip (Y i) →
        C j (T.leaf i) = a) := by
  constructor
  · intro hf
    have hmap (i : Fin r) (hi : Below T v (T.leaf i)) :=
      (map_eq_of_zip_iff (fun j => C j (T.leaf i))
        (intervalOffsets (I (T.leaf i))) (Y i)).mp
        (by simpa [blockReadout, hi] using congrFun hf i)
    have hy (i : Fin r) (hi : ¬ Below T v (T.leaf i)) : Y i = [] := by
      simpa [blockReadout, hi] using (congrFun hf i).symm
    refine ⟨⟨fun i hi => ⟨hI _ hi, hy i hi⟩, ?_⟩, ?_⟩
    · intro i
      by_cases hi : Below T v (T.leaf i)
      · simpa only [intervalOffsets, Finset.length_sort] using (hmap i hi).1
      · simp [hI _ hi, hy i hi, emptyInterval]
    · intro j i a hmem
      by_cases hi : Below T v (T.leaf i)
      · exact (hmap i hi).2 j a hmem
      · simp [hy i hi] at hmem
  · rintro ⟨hfits, hsites⟩
    funext i
    by_cases hi : Below T v (T.leaf i)
    · rw [blockReadout, ite_eq_left hi]
      refine (map_eq_of_zip_iff _ _ _).mpr ⟨?_, fun j a hj => hsites j i a hj⟩
      simpa only [intervalOffsets, Finset.length_sort] using hfits.2 i
    · simp [blockReadout, hi, (hfits.1 i hi).2]

theorem interval_and_site_pruning {A V : Type} [Fintype A] [Nonempty A] [Fintype V]
    {r : ℕ} (T : Tree V r) (b : Template A) (v : V)
    (eta : Interval b.len → ℝ) (Y : Mark A r) :
    oneBlockMass T b v eta Y =
      ∑ J : Fin r → Interval b.len,
        if Fits T v Y J then
          intervalLeafMass T b v eta J * ∏ j, siteLeafMass T b v Y J j
        else 0 := by
  let leaves (I : V → Interval b.len) (i : Fin r) := I (T.leaf i)
  let row (I : V → Interval b.len) := intervalTreeMass T b v eta I
  let site (J : Fin r → Interval b.len) (j : Fin b.len) := siteLeafMass T b v Y J j
  have hcell (I : V → Interval b.len) :
      (∑ C : Fin b.len → V → A,
        if blockReadout T v I C = Y then row I * ∏ j, siteTreeMass T b v j (C j)
        else 0) = if Fits T v Y (leaves I) then row I * ∏ j, site (leaves I) j else 0 := by
    by_cases hI : ∀ u, ¬ Below T v u → I u = emptyInterval b.len
    · have hf (C : Fin b.len → V → A) := readout_iff T v I C Y hI
      simp_rw [hf]
      by_cases hJ : Fits T v Y (leaves I)
      · rw [ite_eq_left hJ]
        have hj : Fits T v Y (fun i => I (T.leaf i)) := hJ
        simp only [hj, true_and]
        unfold site siteLeafMass
        rw [Fintype.prod_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro C _
        rw [Finset.prod_ite_zero]
        by_cases hC : ∀ j i a, (j,a) ∈
            (intervalOffsets (I (T.leaf i))).zip (Y i) → C j (T.leaf i) = a
        · simp [leaves]
        · simp [leaves, hC]
      · have hj : ¬ Fits T v Y (fun i => I (T.leaf i)) := hJ
        simp [hj, hJ]
    · have hz : row I = 0 := by simp [row, intervalTreeMass, hI]
      simp [hz]
  change (∑ I : V → Interval b.len, ∑ C : Fin b.len → V → A,
    if blockReadout T v I C = Y then row I * ∏ j, siteTreeMass T b v j (C j) else 0) = _
  simp_rw [hcell]
  symm
  calc
    _ = ∑ J : Fin r → Interval b.len, ∑ I : V → Interval b.len,
        if J = leaves I ∧ Fits T v Y J then row I * ∏ j, site J j else 0 := by
      apply Finset.sum_congr rfl
      intro J _
      by_cases hJ : Fits T v Y J
      · simp only [hJ, and_true, ite_true, intervalLeafMass, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro I _
        have he : (∀ i, I (T.leaf i) = J i) ↔ J = leaves I := by
          rw [funext_iff]
          simp only [leaves, eq_comm]
        by_cases h : J = leaves I
        · simp only [ite_eq_left (he.mpr h), ite_eq_left h, row, site]
        · simp only [ite_eq_right (fun hh => h (he.mp hh)), ite_eq_right h, zero_mul]
      · simp [hJ]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro I _
      rw [Finset.sum_eq_single (leaves I)]
      · simp
      · intro J _ hJ
        simp [hJ]
      · simp

end EndErosion
