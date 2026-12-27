import LocalHitOdds.Defs

set_option autoImplicit false

namespace LocalHitOdds

open scoped BigOperators

theorem gap_run_series (length opening extension : ℝ) (hn : 0 ≤ length * extension)
    (h : length * extension < 1) :
    HasSum (fun k : ℕ => (length * opening) * (length * extension)^k)
      (length * opening / (1 - length * extension)) := by
  simpa [div_eq_mul_inv, one_div] using (hasSum_geometric_of_lt_one hn h).mul_left (length * opening)

theorem gap_run_cutoff (length opening extension : ℝ) (hstart : 0 < length * opening)
    (hstep : 0 ≤ length * extension) :
    Summable (fun k : ℕ => (length * opening) * (length * extension)^k) ↔
      length * extension < 1 := by
  constructor
  · intro hs
    have h := hs.mul_left (length * opening)⁻¹
    have h' : Summable (fun k : ℕ => (length * extension)^k) := by
      simpa only [← mul_assoc, inv_mul_cancel₀ hstart.ne', one_mul] using h
    have norm := summable_geometric_iff_norm_lt_one.mp h'
    rw [Real.norm_eq_abs, abs_of_nonneg hstep] at norm
    exact norm
  · exact fun h => (gap_run_series length opening extension hstep h).summable

theorem core_mass_from_matches (r d : ℝ) (hn : 0 ≤ r * d) (h : r * d < 1) :
    HasSum (fun k : ℕ => r * (r * d)^k) (r / (1 - r * d)) := by
  simpa [div_eq_mul_inv, one_div] using (hasSum_geometric_of_lt_one hn h).mul_left r

theorem core_count_cutoff (v : ℝ) (hn : 0 ≤ v) :
    Summable (fun k : ℕ => v^k) ↔ v < 1 := by
  simp [summable_geometric_iff_norm_lt_one, Real.norm_eq_abs, abs_of_nonneg hn]

theorem multiple_count_normalizer (v : ℝ) (hn : 0 ≤ v) (h : v < 1) :
    HasSum (fun k : ℕ => (1 - v) * v^k) 1 := by
  have hnz : 1 - v ≠ 0 := sub_ne_zero.mpr (ne_of_gt h)
  simpa [one_div, mul_inv_cancel₀ hnz] using (hasSum_geometric_of_lt_one hn h).mul_left (1 - v)

theorem positive_core_mass {A B : Type*} [Fintype A] [Fintype B] (s : Parameters A B)
    (rpos : 0 < matchMass s) (hcontinue : matchMass s * gapFactor s < 1) :
    0 < totalCoreMass s := by
  exact div_pos rpos (sub_pos.mpr hcontinue)

theorem multi_parameter_cutoff {A B : Type*} [Fintype A] [Fintype B] (s : Parameters A B)
    (rpos : 0 < matchMass s) (outer : 0 < s.theta * spacerMass s)
    (hx : s.alpha * s.extX < 1) (hy : s.eta * s.extY < 1) :
    (FiniteCore s ∧ hitMass s < 1) ↔
      matchMass s * (gapFactor s + s.theta * spacerMass s) < 1 := by
  have contribution := mul_pos rpos outer
  constructor
  · rintro ⟨⟨_, _, stop⟩, hcount⟩
    unfold hitMass totalCoreMass at hcount
    rw [← mul_div_assoc, div_lt_iff₀ (sub_pos.mpr stop)] at hcount
    rw [mul_comm (s.theta * spacerMass s), one_mul] at hcount
    rw [mul_add]
    linarith
  · intro threshold
    rw [mul_add] at threshold
    have stop : matchMass s * gapFactor s < 1 := by linarith
    refine ⟨⟨hx, hy, stop⟩, ?_⟩
    unfold hitMass totalCoreMass
    rw [← mul_div_assoc, div_lt_iff₀ (sub_pos.mpr stop), one_mul, mul_comm (s.theta * spacerMass s)]
    linarith

theorem match_shift_mass {A B : Type*} [Fintype A] [Fintype B]
    (s : Parameters A B) (u c : ℝ) :
    matchMass (shift s u c) = matchMass s * u ^ (-c) := by
  unfold matchMass shift
  simp only [Finset.sum_mul, mul_assoc]

private theorem wordFactors_append {A B : Type*} (s : Parameters A B)
    (x x' : List A) (y y' : List B) :
    (((x ++ x').map (fun a => s.alpha * s.p a)).prod *
      ((y ++ y').map (fun b => s.eta * s.q b)).prod) =
      ((x.map (fun a => s.alpha * s.p a)).prod * (y.map (fun b => s.eta * s.q b)).prod) *
        ((x'.map (fun a => s.alpha * s.p a)).prod * (y'.map (fun b => s.eta * s.q b)).prod) := by
  simp only [List.map_append, List.prod_append]
  ring

theorem empty_path_mass {A B : Type*} (s : Parameters A B)
    (x : List A) (y : List B) (multi : Bool) :
    markedMass s multi ((x, y), []) = nullMass s x y := by
  simp [markedMass, Allowed, query, target, pathWeight]

theorem finite_score_single_cell {A B : Type*} (s : Parameters A B) (multi : Bool)
    (w : ℕ → ℕ → ℝ) :
    finiteScore s multi w 1 1 = 1 + s.theta * w 0 0 := by
  simp [finiteScore, dp.eq_def]

theorem finite_score_empty_x {A B : Type*} (s : Parameters A B) (multi : Bool)
    (w : ℕ → ℕ → ℝ) (n : ℕ) :
    finiteScore s multi w 0 n = 1 := by
  simp [finiteScore, dp.eq_def]

theorem finite_score_empty_y {A B : Type*} (s : Parameters A B) (multi : Bool)
    (w : ℕ → ℕ → ℝ) (m : ℕ) :
    finiteScore s multi w m 0 = 1 := by
  cases m <;> simp [finiteScore, dp.eq_def]


theorem score_shift_cutoff (effectiveMass u c : ℝ)
    (hp : 0 < effectiveMass) (hu : 1 < u) :
    effectiveMass * u ^ (-c) < 1 ↔ Real.log effectiveMass / Real.log u < c := by
  have up : 0 < u := lt_trans zero_lt_one hu
  rw [Real.rpow_neg up.le, ← div_eq_mul_inv,
    div_lt_iff₀ (Real.rpow_pos_of_pos up c), one_mul,
    Real.lt_rpow_iff_log_lt hp up, div_lt_iff₀ (Real.log_pos hu)]

private def wordByLength (A : Type*) : (Σ n : ℕ, Fin n → A) ≃ List A where
  toFun x := List.ofFn x.2
  invFun x := ⟨x.length, x.get⟩
  left_inv := by
    rintro ⟨n, f⟩
    apply Sigma.ext (List.length_ofFn (f := f))
    have widen {m : ℕ} (equal : m = n) : (fun i : Fin m => f (Fin.cast equal i)) ≍ f := by
      subst m
      rfl
    exact (heq_of_eq (funext (List.get_ofFn f))).trans (widen (List.length_ofFn (f := f)))
  right_inv := by
    intro x
    simp

private theorem lettersSum {A : Type*} [Fintype A] (p : A → ℝ) (n : ℕ) :
    (∑ x : Fin n → A, lettersMass p x) = (∑ a, p a)^n := by
  classical
  calc
    _ = ∏ _i : Fin n, ∑ a, p a := (Fintype.prod_sum (fun (_ : Fin n) (a : A) => p a)).symm
    _ = _ := by simp

theorem geometric_word_normalized {A : Type*} [Fintype A] (p : A → ℝ)
    (hp : ∑ a, p a = 1) (hn : ∀ a, 0 ≤ p a) (length : ℝ)
    (hl : 0 ≤ length) (hs : length < 1) :
    HasSum (fun x : List A => (1 - length) * (x.map fun a => length * p a).prod) 1 := by
  classical
  let f : (Σ n : ℕ, Fin n → A) → ℝ :=
    fun x => (1 - length) * (List.ofFn x.2 |>.map fun a => length * p a).prod
  have nonneg (x) : 0 ≤ f x := by
    dsimp [f]
    apply mul_nonneg (sub_nonneg.mpr hs.le)
    exact List.prod_nonneg (by
      intro v hv
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hv
      exact mul_nonneg hl (hn a))
  have inner (n : ℕ) : HasSum (fun x : Fin n → A => f ⟨n, x⟩) ((1 - length) * length^n) := by
    have h := hasSum_fintype (fun x : Fin n → A => f ⟨n, x⟩)
    have coeff : (∑ x : Fin n → A, f ⟨n, x⟩) = (1 - length) * length^n := by
      simp only [f, List.map_ofFn, List.prod_ofFn, Function.comp_apply, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum, mul_assoc]
      rw [show (∑ x : Fin n → A, ∏ i, p (x i)) = 1 from by simpa [lettersMass, hp] using lettersSum p n]
      ring
    exact coeff ▸ h
  have outer : HasSum (fun n : ℕ => (1 - length) * length^n) 1 := multiple_count_normalizer _ hl hs
  have groups : (fun n => ∑' x : Fin n → A, f ⟨n, x⟩) = fun n => (1 - length) * length^n :=
    funext fun n => (inner n).tsum_eq
  have sums := (summable_sigma_of_nonneg nonneg).mpr
    ⟨fun n => (inner n).summable, groups.symm ▸ outer.summable⟩
  have hsum : HasSum f 1 := outer.sigma_of_hasSum inner sums
  exact (wordByLength A).hasSum_iff.mp hsum


theorem null_normalized {A B : Type*} [Fintype A] [Fintype B]
    (s : Parameters A B) (hv : Valid s) :
    HasSum (fun xy : List A × List B => nullMass s xy.1 xy.2) 1 := by
  obtain ⟨hp, hq, hp1, hq1, _, ha, he, _⟩ := hv
  let fx (x : List A) := (1 - s.alpha) * (x.map fun a => s.alpha * s.p a).prod
  let fy (y : List B) := (1 - s.eta) * (y.map fun b => s.eta * s.q b).prod
  have hx : HasSum fx 1 := geometric_word_normalized _ hp1 (fun a => (hp a).le) _ ha.1.le ha.2
  have hy : HasSum fy 1 := geometric_word_normalized _ hq1 (fun b => (hq b).le) _ he.1.le he.2
  have nonnegX (x : List A) : 0 ≤ fx x := by
    apply mul_nonneg (sub_nonneg.mpr ha.2.le)
    apply List.prod_nonneg
    intro m hm
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hm
    exact mul_nonneg ha.1.le (hp a).le
  have nonnegY (y : List B) : 0 ≤ fy y := by
    apply mul_nonneg (sub_nonneg.mpr he.2.le)
    apply List.prod_nonneg
    intro m hm
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hm
    exact mul_nonneg he.1.le (hq b).le
  have fibers (x : List A) : HasSum (fun y => fx x * fy y) (fx x) := by
    simpa using hy.mul_left (fx x)
  have sums : Summable (fun xy : List A × List B => fx xy.1 * fy xy.2) := by
    apply (summable_prod_of_nonneg (fun xy => mul_nonneg (nonnegX xy.1) (nonnegY xy.2))).mpr
    exact ⟨fun x => (fibers x).summable, (funext fun x => (fibers x).tsum_eq).symm ▸ hx.summable⟩
  have mass : (fun xy : List A × List B => nullMass s xy.1 xy.2) =
      (fun xy : List A × List B => fx xy.1 * fy xy.2) := by
    funext xy
    simp only [nullMass, fx, fy]
    ring
  rw [mass]
  simpa using hx.mul hy sums

theorem finite_single_target {A B : Type*} [Fintype B] (s : Parameters A B)
    (multi : Bool) (x : Fin 1 → A) (hq : (∑ b, s.q b) = 1) :
    (∑ y : Fin 1 → B, lettersMass s.q y * finiteScore s multi (observed s x y) 1 1) =
      finiteScore s multi (queryAverage s x) 1 1 := by
  classical
  simp only [finite_score_single_cell, lettersMass, Fin.prod_univ_one, observed, queryAverage,
    Nat.zero_lt_succ, dite_true]
  calc
    _ = ∑ b : B, s.q b * (1 + s.theta * s.w (x 0) b) := by
      exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) B) _ _ fun _ => rfl
    _ = _ := by
      simp only [mul_add, mul_one, Finset.sum_add_distrib, hq]
      rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro b _
      ring
      rfl


private noncomputable def rawLetters {A B : Type*} (s : Parameters A B) (b : Block A B) : ℝ :=
  (b.1.map (fun a => s.alpha * s.p a)).prod * (b.2.map (fun b => s.eta * s.q b)).prod

private theorem marked_body_factors {A B : Type*} (s : Parameters A B)
    (parts : List (Core A B × Block A B)) :
    rawLetters s
      (parts.flatMap (fun part => coreQuery part.1 ++ part.2.1),
        parts.flatMap (fun part => coreTarget part.1 ++ part.2.2)) *
      (parts.map fun part => coreWeight s part.1).prod =
        (parts.map fun part => bodyMass s part.1 * rawLetters s part.2).prod := by
  induction parts with
  | nil => simp [rawLetters]
  | cons part parts ih =>
      simp only [List.flatMap_cons, List.map_cons, List.prod_cons]
      conv_lhs =>
        arg 1
        unfold rawLetters
        rw [wordFactors_append, wordFactors_append]
      rw [← ih]
      simp only [bodyMass, rawLetters]
      ring

theorem marked_path_factorization {A B : Type*} (s : Parameters A B)
    (multi : Bool) (a : Outcome A B) (allowed : Allowed s.ordered multi a) :
    markedMass s multi a =
      (1 - s.alpha) * (1 - s.eta) * rawLetters s a.1 *
        s.theta^a.2.length * (a.2.map fun part => bodyMass s part.1 * rawLetters s part.2).prod := by
  classical
  unfold markedMass
  rw [if_pos allowed, ← marked_body_factors]
  unfold nullMass query target pathWeight
  simp only [rawLetters]
  rw [show
    (1 - s.alpha) * (1 - s.eta) *
      (List.map (fun b => s.alpha * s.p b) (a.1.1 ++ a.2.flatMap (fun part => coreQuery part.1 ++ part.2.1))).prod *
      (List.map (fun b => s.eta * s.q b) (a.1.2 ++ a.2.flatMap (fun part => coreTarget part.1 ++ part.2.2))).prod =
    (1 - s.alpha) * (1 - s.eta) *
      ((List.map (fun b => s.alpha * s.p b) (a.1.1 ++ a.2.flatMap (fun part => coreQuery part.1 ++ part.2.1))).prod *
      (List.map (fun b => s.eta * s.q b) (a.1.2 ++ a.2.flatMap (fun part => coreTarget part.1 ++ part.2.2))).prod) from by ring,
      wordFactors_append]
  ring

theorem generator_path_ratio {A B : Type*} [Fintype A] [Fintype B]
    (s : Parameters A B) (ha : s.alpha < 1) (he : s.eta < 1)
    (hK : 0 < totalCoreMass s) (multi : Bool) (a : Outcome A B) :
    generatorMass s multi a =
      markedMass s multi a * (if multi then 1 - hitMass s else (1 + hitMass s)⁻¹) := by
  classical
  by_cases allowed : Allowed s.ordered multi a
  · have e : (1 - s.alpha) * (1 - s.eta) ≠ 0 :=
      mul_ne_zero (sub_pos.mpr ha).ne' (sub_pos.mpr he).ne'
    rw [marked_path_factorization s multi a allowed]
    unfold generatorMass
    rw [if_pos allowed]
    have term : ∀ (part : Core A B × Block A B),
        bodyMass s part.1 / totalCoreMass s * nullMass s part.2.1 part.2.2 =
          (((1 - s.alpha) * (1 - s.eta)) / totalCoreMass s) *
            (bodyMass s part.1 * rawLetters s part.2) := by
      intro part
      unfold nullMass rawLetters
      simp only [div_eq_mul_inv]
      ring
    simp_rw [term]
    rw [List.prod_map_mul]
    have constants :
        (a.2.map fun _ => ((1 - s.alpha) * (1 - s.eta)) / totalCoreMass s).prod =
          (((1 - s.alpha) * (1 - s.eta)) / totalCoreMass s)^a.2.length := by
      change ((a.2.map (Function.const _ _))).prod = _
      rw [List.map_const, List.prod_replicate]
    rw [constants]
    have cancel :
        hitMass s * (((1 - s.alpha) * (1 - s.eta)) / totalCoreMass s) = s.theta := by
      unfold hitMass spacerMass
      field_simp
    let correction := if multi then 1 - hitMass s else (1 + hitMass s)⁻¹
    let factors := (a.2.map fun part => bodyMass s part.1 * rawLetters s part.2).prod
    calc
      _ = (hitMass s * (((1 - s.alpha) * (1 - s.eta)) / totalCoreMass s)) ^ a.2.length *
          correction * nullMass s a.1.1 a.1.2 * factors := by
        rw [mul_pow]
        unfold correction factors
        ring
      _ = _ := by
        rw [cancel]
        unfold correction factors nullMass rawLetters
        ring
  · simp [generatorMass, markedMass, allowed]


theorem single_count_normalizer (v : ℝ) :
    ∑ k : Fin 2, v ^ (k : ℕ) = 1 + v := by
  simp [Fin.sum_univ_two]

theorem multiple_count_sum (v : ℝ) (hn : 0 ≤ v) (h : v < 1) :
    HasSum (fun k : ℕ => v^k) (1 / (1 - v)) := by
  simpa only [one_div] using hasSum_geometric_of_lt_one hn h

theorem finite_single_pair {A B : Type*} [Fintype A] [Fintype B] (s : Parameters A B)
    (multi : Bool) (hp : (∑ a, s.p a) = 1) (hq : (∑ b, s.q b) = 1) :
    (∑ x : Fin 1 → A, ∑ y : Fin 1 → B,
      lettersMass s.p x * lettersMass s.q y * finiteScore s multi (observed s x y) 1 1) =
      finiteScore s multi (averageMatch s) 1 1 := by
  classical
  simp_rw [mul_assoc, ← Finset.mul_sum, finite_single_target s multi _ hq]
  simp only [finite_score_single_cell, lettersMass, Fin.prod_univ_one, queryAverage,
    averageMatch, Nat.zero_lt_succ, dite_true]
  calc
    _ = ∑ a : A, s.p a * (1 + s.theta * ∑ b, s.q b * s.w a b) := by
      exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) A) _ _ fun _ => rfl
    _ = _ := by
      simp only [mul_add, mul_one, Finset.sum_add_distrib, hp]
      rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro a _
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      ring

end LocalHitOdds
