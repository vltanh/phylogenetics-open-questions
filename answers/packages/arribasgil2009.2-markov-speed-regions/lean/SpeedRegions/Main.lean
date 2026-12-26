import SpeedRegions.Defs

set_option autoImplicit false

open scoped BigOperators Matrix

namespace SpeedRegionsChallenge

open SpeedRegions

private lemma arrival_eq {k : ℕ} (p : Parameters k) (values : State k → ℝ)
    (t : State k) : denseArrival p values t = compressedArrival p values t := by
  classical
  rcases t with ⟨j, b⟩
  unfold denseArrival compressedArrival transition
  simp only [mul_add, Finset.sum_add_distrib]
  rw [show (∑ s : State k, values s * (if s = (j, b) then p.continueP s else 0)) =
      values (j, b) * p.continueP (j, b) by
    simp [Finset.sum_ite_eq', mul_ite]]
  rw [mul_comm (values (j, b))]
  congr 1
  by_cases hb : b = 0
  · simp only [hb, ite_eq_left, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [localExit, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    ring
  · simp only [hb, ite_false, Fintype.sum_prod_type]
    simp [localExit, mul_ite, mul_assoc]

/-- The separated recurrence computes the same exact grid likelihood. -/
theorem compressed_grid {k : ℕ} (p : Parameters k) (v : State k → ℝ)
    (emit : Grid k) (x : Coord) :
    likelihood p v emit true x = likelihood p v emit false x := by
  have eq (n : ℕ) : forward p v emit true n = forward p v emit false n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      funext y s
      simp only [forward, forwardStep, ih]
      cases predecessor s.2 y with
      | none => rfl
      | some z => simp [arrival_eq]
  simp only [likelihood, eq]

private lemma vanishes_under_substochastic {ι : Type} [Fintype ι]
    (Q : Matrix ι ι ℝ)
    (transient : ∀ a, ∑ b, Q a b < 1) (x : ι → ℝ) (hx : ∀ a, 0 ≤ x a)
    (hstep : ∀ b, x b ≤ ∑ a, Q a b * x a) :
    x = 0 := by
  classical
  by_contra h
  obtain ⟨a, ha⟩ : ∃ a, 0 < x a := by
    by_contra! hz
    exact h (funext fun a => le_antisymm (hz a) (hx a))
  have hmass : (∑ b, x b) ≤ ∑ a, (∑ b, Q a b) * x a := by
    calc
      _ ≤ ∑ b, ∑ a, Q a b * x a := Finset.sum_le_sum fun b _ => hstep b
      _ = _ := by rw [Finset.sum_comm]; simp only [Finset.sum_mul]
  have hlt : (∑ a, (∑ b, Q a b) * x a) < ∑ a, x a := by
    apply Finset.sum_lt_sum
    · intro b _
      simpa using mul_le_mul_of_nonneg_right (transient b).le (hx b)
    · exact ⟨a, Finset.mem_univ a, by simpa using mul_lt_mul_of_pos_right (transient a) ha⟩
  exact (not_lt_of_ge hmass) hlt

private lemma local_visits (B : Matrix Fragment Fragment ℝ)
    (hB : ∀ a b, 0 ≤ B a b) (hrows : ∀ a, ∑ b, B a b = 1)
    (hanchor : ∀ a, 0 < B a 0) :
    ∃! x : Fragment → ℝ,
      (∀ b, 0 ≤ x b) ∧ x 0 = 1 ∧ (∀ b, b ≠ 0 → x b = ∑ a, x a * B a b) := by
  let Q : Matrix Fragment Fragment ℝ := fun a b => if b = 0 then 0 else B a b
  let A : Matrix Fragment Fragment ℝ := 1 - Q.transpose
  let e : Fragment → ℝ := fun b => if b = 0 then 1 else 0
  have hQ (a b : Fragment) : 0 ≤ Q a b := by
    by_cases hb : b = 0 <;> simp [Q, hb, hB]
  have hsub (a : Fragment) : ∑ b, Q a b < 1 := by
    have hmem := Finset.mem_univ (0 : Fragment)
    have hleft := Finset.sum_erase_add Finset.univ (Q a) hmem
    have hright := Finset.sum_erase_add Finset.univ (B a) hmem
    have heq : (∑ b ∈ Finset.univ.erase (0 : Fragment), Q a b) =
        ∑ b ∈ Finset.univ.erase (0 : Fragment), B a b :=
      Finset.sum_congr rfl fun b hb => by simp [Q, Finset.ne_of_mem_erase hb]
    rw [heq] at hleft
    simp only [Q, ite_eq_left] at hleft
    linarith [hrows a, hanchor a]
  have hpoint (x : Fragment → ℝ) (b : Fragment) :
      (A *ᵥ x) b = x b - ∑ a, Q a b * x a := by
    have hA : A *ᵥ x = x - Q.transpose *ᵥ x := by simp [A, Matrix.sub_mulVec]
    rw [hA]
    rfl
  have hkern (x : Fragment → ℝ) (hh : A *ᵥ x = 0) : x = 0 := by
    have heq (b : Fragment) : x b = ∑ a, Q a b * x a := by
      have h := congrFun hh b
      rw [hpoint] at h
      exact sub_eq_zero.mp h
    have h := vanishes_under_substochastic Q hsub (fun b => |x b|)
      (fun b => abs_nonneg (x b)) (fun b => by
        conv_lhs => rw [heq b]
        simpa only [abs_mul, abs_of_nonneg (hQ _ _)] using
          (Finset.abs_sum_le_sum_abs (fun a => Q a b * x a) Finset.univ))
    funext b
    have hb : |x b| = 0 := congrFun h b
    exact abs_eq_zero.mp hb
  have hinj : Function.Injective A.mulVec := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply hkern
    rw [Matrix.mulVec_sub, hxy, sub_self]
  have hsurj := Matrix.mulVec_surjective_iff_isUnit.mpr
    (Matrix.mulVec_injective_iff_isUnit.mp hinj)
  obtain ⟨x, hx⟩ := hsurj e
  have hsolution (b : Fragment) : x b = e b + ∑ a, Q a b * x a := by
    have h := congrFun hx b
    rw [hpoint] at h
    linarith
  have hnegative : (fun b => max (-(x b)) 0) = 0 := by
    apply vanishes_under_substochastic Q hsub
    · intro b
      exact le_max_right _ _
    · intro b
      apply max_le
      · have hsum : (∑ a, Q a b * -(x a)) ≤ ∑ a, Q a b * max (-(x a)) 0 :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (hQ a b)
        simp only [mul_neg, Finset.sum_neg_distrib] at hsum
        have he : 0 ≤ e b := by by_cases hb : b = 0 <;> simp [e, hb]
        linarith [hsolution b]
      · exact Finset.sum_nonneg fun a _ => mul_nonneg (hQ a b) (le_max_right _ _)
  refine ⟨x, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro b
    have hz : max (-(x b)) 0 = 0 := congrFun hnegative b
    linarith [le_max_left (-(x b)) 0]
  · simpa [e, Q] using hsolution 0
  · intro b hb
    simpa [e, Q, hb, mul_comm] using hsolution b
  · intro z hz
    apply hinj
    funext b
    rw [hx, hpoint]
    by_cases hb : b = 0
    · simpa [e, Q, hb] using hz.2.1
    · have hh := hz.2.2 b hb
      simp only [e, Q, hb, ite_false]
      exact sub_eq_zero.mpr (by simpa [mul_comm] using hh)

/-- The transient boundary equations determine each region's visit row. -/
theorem visits_unique {k : ℕ} (p : Parameters k) (valid : p.Valid) :
    ∃! v : State k → ℝ, Visits p v := by
  classical
  obtain ⟨_, _, _, _, _, hp, hrows, ha, _⟩ := valid
  choose v hv huniq using fun i => local_visits (p.boundary i) (hp i) (hrows i) (ha i)
  refine ⟨fun s => v s.1 s.2, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact fun s => (hv s.1).1 s.2
  · exact fun i => (hv i).2.1
  · exact fun i => (hv i).2.2
  intro w hw
  funext s
  exact congrFun (huniq s.1 (fun b => w (s.1, b))
    ⟨fun b => hw.1 (s.1, b), hw.2.1 s.1, hw.2.2 s.1⟩) s.2

private lemma exit_flow {k : ℕ} (p : Parameters k) (v : State k → ℝ)
    (hrows : ∀ i a, ∑ b, p.boundary i a b = 1)
    (hanchor : ∀ i, v (i, 0) = 1)
    (hfast : ∀ i b, b ≠ 0 → v (i, b) = ∑ a, v (i, a) * p.boundary i a b)
    (i : Fin k) : ∑ a, v (i, a) * p.boundary i a 0 = 1 := by
  let e : Fragment → ℝ := fun b => ∑ a, v (i, a) * p.boundary i a b
  have heq : ∑ b, e b = ∑ b : Fragment, v (i, b) := by
    simp only [e]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hrows, mul_one]
  have hsum : (∑ b ∈ Finset.univ.erase (0 : Fragment), e b) =
      ∑ b ∈ Finset.univ.erase (0 : Fragment), v (i, b) := by
    apply Finset.sum_congr rfl
    intro b hb
    exact (hfast i b (Finset.ne_of_mem_erase hb)).symm
  have hmem := Finset.mem_univ (0 : Fragment)
  have hl := Finset.sum_erase_add Finset.univ e hmem
  have hr := Finset.sum_erase_add Finset.univ (fun b : Fragment => v (i, b)) hmem
  change e 0 = 1
  rw [← hanchor i]
  linarith

/-- The normalized column occupancy weights satisfy the renewal flow equations. -/
theorem stationary_region {k : ℕ} (p : Parameters k) (valid : p.Valid)
    (v : State k → ℝ) (visits : Visits p v) :
    (∀ i, ∑ a, v (i, a) * p.boundary i a 0 = 1) ∧
    (∑ s, stationary p v s) = 1 ∧
    (∀ t, ∑ s, stationary p v s * transition p s t = stationary p v t) := by
  obtain ⟨_, _, hrho, hrho_sum, hrho_stat, _, hrows, _, hr⟩ := valid
  obtain ⟨hv, ha, hf⟩ := visits
  have he := exit_flow p v hrows ha hf
  have hs (s : State k) : 0 < stop p s := sub_pos.mpr (hr s).2
  have hZ : 0 < normalizer p v := by
    obtain ⟨i, hi⟩ : ∃ i, 0 < p.regionWeights i := by
      by_contra! h
      have hz (i : Fin k) : p.regionWeights i = 0 := le_antisymm (h i) (hrho i)
      simp [hz] at hrho_sum
    apply lt_of_lt_of_le (b := p.regionWeights i * v (i, 0) / stop p (i, 0))
    · exact div_pos (mul_pos hi (by simp [ha])) (hs (i, 0))
    · exact Finset.single_le_sum
        (fun s _ => div_nonneg (mul_nonneg (hrho s.1) (hv s)) (hs s).le)
        (Finset.mem_univ (i, 0))
  have hex (s : State k) :
      stationary p v s * stop p s = p.regionWeights s.1 * v s / normalizer p v := by
    unfold stationary
    field_simp [(hs s).ne', hZ.ne']
  refine ⟨he, ?_, ?_⟩
  · simp only [stationary, ← div_div, ← Finset.sum_div]
    exact div_self hZ.ne'
  intro t
  change denseArrival p (stationary p v) t = _
  rw [arrival_eq]
  have hlocal (i : Fin k) (b : Fragment) :
      localExit p (stationary p v) i b =
        p.regionWeights i / normalizer p v * ∑ a, v (i, a) * p.boundary i a b := by
    simp only [localExit, hex, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  have hnew :
      (if t.2 = 0 then ∑ i, localExit p (stationary p v) i 0 * p.outer i t.1
       else localExit p (stationary p v) t.1 t.2) = stationary p v t * stop p t := by
    rcases t with ⟨j, b⟩
    by_cases hb : b = 0
    · subst b
      simp only [ite_eq_left, hlocal, he, mul_one, hex, ha]
      simp_rw [div_mul_eq_mul_div]
      rw [← Finset.sum_div, hrho_stat]
    · simp only [hb, ite_false, hlocal, hex, ← hf j b hb]
      ring
  rw [compressedArrival, hnew, stop]
  ring

private lemma hankel_factors {k d : ℕ} (rho prob : Fin d → ℝ)
    (outer : Matrix (Fin d) (Fin d) ℝ) :
    ∃ L : Matrix (Fin k) (Fin d) ℝ, ∃ R : Matrix (Fin d) (Fin k) ℝ,
      Hankel k (successMoment rho prob outer) = L * R := by
  let M : Matrix (Fin d) (Fin d) ℝ := fun i j => outer i j * prob j
  let L : Matrix (Fin k) (Fin d) ℝ := fun a i => ∑ t, rho t * prob t * (M ^ a.val) t i
  let R : Matrix (Fin d) (Fin k) ℝ := fun i b => ∑ t, (M ^ b.val) i t
  refine ⟨L, R, ?_⟩
  ext a b
  change (∑ i, ∑ j, rho i * prob i * (M ^ (a.val + b.val)) i j) = (L * R) a b
  simp only [pow_add, Matrix.mul_apply]
  change (∑ i, ∑ j, rho i * prob i * ∑ m, (M ^ a.val) i m * (M ^ b.val) m j) =
    ∑ m, (∑ i, rho i * prob i * (M ^ a.val) i m) * ∑ j, (M ^ b.val) m j
  conv_lhs =>
    simp only [Finset.mul_sum]
    enter [2, i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_rhs => simp only [Finset.sum_mul, Finset.mul_sum]
  conv_lhs =>
    enter [2, m]
    rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- A nonsingular success Hankel minor forces at least that many hidden states. -/
theorem hidden_state_bound {k d : ℕ} (sequence : ℕ → ℝ)
    (nonsingular : (Hankel k sequence).det ≠ 0)
    (rho prob : Fin d → ℝ) (outer : Matrix (Fin d) (Fin d) ℝ)
    (realizes : ∀ n, sequence n = successMoment rho prob outer n) : k ≤ d := by
  obtain ⟨L, R, hf⟩ := hankel_factors (k := k) rho prob outer
  have heq : sequence = successMoment rho prob outer := funext realizes
  have hr := Matrix.rank_of_det_ne_zero nonsingular
  rw [heq, hf] at hr
  have hL := Matrix.rank_mul_le_left L R
  have hR := Matrix.rank_le_card_width L
  simpa [hr] using hL.trans hR

/-- The rank-one redraw perturbation gives the coefficient recurrence. -/
theorem resolvent_moment {k : ℕ} (rho probability : Fin k → ℝ) (eta : ℝ) (n : ℕ) :
    successMoment rho probability (redraw rho eta) n =
      transformedMoment rho probability eta n + eta *
        ∑ j ∈ Finset.range n, successMoment rho probability (redraw rho eta) j *
          transformedMoment rho probability eta (n - 1 - j) := by
  let f := successMoment rho probability (redraw rho eta)
  let M : Matrix (Fin k) (Fin k) ℝ := fun i j => redraw rho eta i j * probability j
  let x : Fin k → ℝ := fun i => (1 - eta) * probability i
  let w : Fin k → ℝ := fun i => rho i * probability i
  let y : ℕ → Fin k → ℝ := fun m => M ^ m *ᵥ (fun _ => 1)
  have hf (m : ℕ) : f m = ∑ i, w i * y m i := by
    simp only [f, w, y, M, successMoment, Matrix.mulVec, dotProduct, mul_one, Finset.mul_sum]
  have hy (m : ℕ) (i : Fin k) : y (m + 1) i = x i * y m i + eta * f m := by
    change (M ^ (m + 1) *ᵥ (fun _ => 1)) i = _
    rw [pow_succ', ← Matrix.mulVec_mulVec, hf]
    change (M *ᵥ y m) i = _
    simp only [Matrix.mulVec, dotProduct, M, redraw, add_mul, Finset.sum_add_distrib]
    have hdiag :
        (∑ j, (if i = j then 1 - eta else 0) * probability j * y m j) = x i * y m i := by
      simp [ite_mul, x]
    rw [hdiag, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    simp only [w]
    ring
  have hy_closed (m : ℕ) (i : Fin k) :
      y m i = x i ^ m + eta * ∑ j ∈ Finset.range m, f j * x i ^ (m - 1 - j) := by
    induction m with
    | zero => simp [y]
    | succ m ih =>
      rw [hy, ih, Finset.sum_range_succ, pow_succ']
      have hscale :
          x i * (∑ j ∈ Finset.range m, f j * x i ^ (m - 1 - j)) =
            ∑ j ∈ Finset.range m, f j * x i ^ (m - j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        have hlt := Finset.mem_range.mp hj
        have he : m - j = (m - 1 - j) + 1 := by omega
        rw [he, pow_succ']
        ring
      rw [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, ← hscale]
      ring
  change f n = _
  rw [hf n]
  simp_rw [hy_closed n]
  change (∑ i, w i * (x i ^ n + eta * ∑ j ∈ Finset.range n, f j * x i ^ (n - 1 - j))) =
    (∑ i, w i * x i ^ n) + eta * ∑ j ∈ Finset.range n, f j * ∑ i, w i * x i ^ (n - 1 - j)
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Distinct speed nodes with positive masses have a positive transformed Hankel determinant. -/
theorem transformed_rank {k : ℕ} (rho probability : Fin k → ℝ) (eta : ℝ)
    (weights : Weights rho) (speeds : Speeds probability) (he : eta < 1) :
    0 < (Hankel k (transformedMoment rho probability eta)).det := by
  let x : Fin k → ℝ := fun i => (1 - eta) * probability i
  let w : Fin k → ℝ := fun i => rho i * probability i
  let V := Matrix.vandermonde x
  have hV : V.det ≠ 0 := by
    apply Matrix.det_vandermonde_ne_zero_iff.mpr
    intro i j hij
    exact speeds.2 (mul_left_cancel₀ (sub_pos.mpr he).ne' hij)
  have hw : 0 < (Matrix.diagonal w).det := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_pos fun i _ => mul_pos (weights.1 i) (speeds.1 i).1
  have hform : Hankel k (transformedMoment rho probability eta) =
      V.transpose * Matrix.diagonal w * V := by
    ext a b
    rw [Matrix.mul_apply]
    simp only [Hankel, transformedMoment, Matrix.mul_diagonal, Matrix.transpose_apply,
      V, Matrix.vandermonde, Matrix.of_apply, x, w, pow_add]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hform, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  calc
    V.det * (Matrix.diagonal w).det * V.det =
      (Matrix.diagonal w).det * V.det ^ 2 := by ring
    _ > 0 := mul_pos hw (sq_pos_of_ne_zero hV)

end SpeedRegionsChallenge
