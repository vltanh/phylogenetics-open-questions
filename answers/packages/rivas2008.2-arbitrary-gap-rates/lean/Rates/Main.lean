import Rates.Defs

set_option autoImplicit false

open scoped BigOperators Matrix

namespace RatesChallenge

open Rates

/-- A finite alphabet rate matrix acquires the correct gap row and gap column. -/
theorem augmented_generator {A : Type} [Fintype A] [DecidableEq A]
    (p : Params A) (hp : p.Valid) :
    (∀ i j, i ≠ j → 0 ≤ augmented p i j) ∧ (∀ i, ∑ j, augmented p i j = 0) := by
  obtain ⟨hq, hrows, hd, hb, hp, hsum⟩ := hp
  constructor
  · intro i j hij
    cases i with
    | none =>
      cases j with
      | none => exact (hij rfl).elim
      | some b => exact mul_nonneg hb (hp b)
    | some a =>
      cases j with
      | none => exact hd a
      | some b =>
        have hab : a ≠ b := fun h => hij (congrArg some h)
        simpa [augmented, hab] using hq a b hab
  · intro i
    rw [Fintype.sum_option]
    cases i with
    | none =>
      simp only [augmented, ← Finset.mul_sum, hsum, mul_one, neg_add_cancel]
    | some a =>
      simp only [augmented, Finset.sum_sub_distrib, hrows, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true, zero_sub, add_neg_cancel]

/-- Tag-preserving substitutions and untagged births define valid rates. -/
theorem marked_valid {A T : Type} [Fintype A] [Fintype T] [DecidableEq T]
    (p : Params A) (hp : p.Valid) : (markedParams (T := T) p).Valid := by
  classical
  obtain ⟨hq, hrows, hd, hb, hp, hsum⟩ := hp
  refine ⟨?_, ?_, fun a => hd a.1, hb, ?_, ?_⟩
  · intro a b hn
    by_cases ht : a.2 = b.2
    · have h : a.1 ≠ b.1 := fun h => hn (Prod.ext h ht)
      simpa [markedParams, ht] using hq a.1 b.1 h
    · simp [markedParams, ht]
  · intro a
    simp only [Fintype.sum_prod_type, markedParams, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      hrows]
  · intro a
    by_cases ht : a.2 = none <;> simp [markedParams, ht, hp]
  · simp only [Fintype.sum_prod_type, markedParams]
    simp [hsum]

/-- Ordered convolution at a target uses only substring coefficients. -/
theorem convolution_local {A : Type} (w : Word A) (f g f' g' : Series A)
    (hf : ∀ u, Contains w u → f u = f' u) (hg : ∀ u, Contains w u → g u = g' u) :
    convolution f g w = convolution f' g' w := by
  unfold convolution
  congr 1
  apply List.map_congr_left
  intro uv h
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
  change f (w.take i) * g (w.drop i) = f' (w.take i) * g' (w.drop i)
  rw [hf _ ⟨[], w.drop i, by simp⟩,
      hg _ ⟨w.take i, [], by simp⟩]

/-- Removing the trace from a valid edit gives the corresponding word edit. -/
theorem trace_projects {A : Type} (history : History A) (w : TracedWord A) (e : Edit A)
    (validSubstitution : ∀ i a, e = .substitution i a → i < w.length) :
    (editTrace history w e).2.map Prod.fst = editWord (w.map Prod.fst) e := by
  cases e with
  | substitution i a =>
    have hi := validSubstitution i a rfl
    simp only [editTrace, editWord, List.getElem?_eq_getElem hi]
    cases w[i]
    simp [List.map_take, List.map_drop]
  | deletion i => simp [editTrace, editWord, List.map_take, List.map_drop]
  | insertion i a => simp [editTrace, editWord, List.map_take, List.map_drop]
  | holding => rfl

private lemma power_rowSum {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (q : ℝ) (hq : ∀ i, ∑ j, M i j = q)
    (n : ℕ) (i : ι) : ∑ j, (M ^ n) i j = q ^ n := by
  induction n with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hq, ← Finset.sum_mul, ih]

set_option backward.isDefEq.respectTransparency false in
private lemma exp_coefficients {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) :
    Summable (fun n : ℕ => fun i j => (↑n.factorial : ℝ)⁻¹ * (M ^ n) i j) := by
  open scoped Matrix.Norms.Operator in
  exact NormedSpace.expSeries_summable' (𝕂 := ℝ) M

private lemma exp_entry {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (i j : ι) :
    NormedSpace.exp M i j =
      ∑' n : ℕ, (↑n.factorial : ℝ)⁻¹ * (M ^ n) i j := by
  rw [NormedSpace.exp_eq_tsum ℝ]
  let F : ℕ → ι → ι → ℝ := fun n i j => (↑n.factorial : ℝ)⁻¹ * (M ^ n) i j
  let h : Summable F := exp_coefficients M
  change (∑' n, F n) i j = _
  rw [Pi.tsum_apply h, Pi.tsum_apply (Pi.summable.mp h i)]

private lemma exp_rowSum {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (q : ℝ) (hq : ∀ i, ∑ j, M i j = q)
    (i : ι) : ∑ j, NormedSpace.exp M i j = Real.exp q := by
  simp only [exp_entry]
  have hs (j : ι) := Pi.summable.mp (Pi.summable.mp (exp_coefficients M) i) j
  rw [← Summable.tsum_finsetSum (fun j _ => hs j)]
  simp only [← Finset.mul_sum, power_rowSum M q hq]
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  rfl

private lemma nonnegative_power {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hM : ∀ i j, 0 ≤ M i j) (n : ℕ) (i j : ι) :
    0 ≤ (M ^ n) i j := by
  induction n generalizing i j with
  | zero => simp [Matrix.one_apply]; split <;> norm_num
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (ih _ _) (hM _ _)

/-- Finite-time augmented exponential rows are probability vectors with positive diagonal. -/
theorem column_stochastic {A : Type} [Fintype A] [DecidableEq A]
    (p : Params A) (valid : p.Valid) (t : ℝ) (nonneg : 0 ≤ t) :
    (∀ i j, 0 ≤ columnP p t i j) ∧ (∀ i, ∑ j, columnP p t i j = 1) ∧
      (∀ i, 0 < columnP p t i i) := by
  let R := augmented p
  let c := ∑ i : Option A, |R i i|
  let X : Matrix (Option A) (Option A) ℝ := t • R
  let S : Matrix (Option A) (Option A) ℝ := X + (t * c) • 1
  have hR := augmented_generator p valid
  have hS (i j : Option A) : 0 ≤ S i j := by
    by_cases h : i = j
    · subst j
      have hci : |R i i| ≤ c := Finset.single_le_sum
        (fun k _ => abs_nonneg (R k k)) (Finset.mem_univ i)
      have hi := (neg_le_abs (R i i)).trans hci
      simpa [S, X, ← mul_add] using mul_nonneg nonneg (neg_le_iff_add_nonneg'.mp hi)
    · simpa [S, X, h] using mul_nonneg nonneg (hR.1 i j h)
  have heq : NormedSpace.exp S = Real.exp (t * c) • columnP p t := by
    have hs : NormedSpace.exp ((t * c) • (1 : Matrix (Option A) (Option A) ℝ)) =
        Real.exp (t * c) • 1 := by
      rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.exp_diagonal,
        ← Matrix.diagonal_smul]
      congr 1
      funext i
      simp [Real.exp_eq_exp_ℝ]
    rw [show S = (t * c) • 1 + X by unfold S; ac_rfl,
      Matrix.exp_add_of_commute _ _ ((Commute.one_left X).smul_left (t * c)), hs,
      smul_mul_assoc, one_mul]
    rfl
  have hrow (i : Option A) : ∑ j, S i j = t * c := by
    have hr : ∑ j, R i j = 0 := hR.2 i
    simp only [S, X, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hr, Matrix.one_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      mul_zero, zero_add, mul_one]
  have hscaled (i j : Option A) :
      NormedSpace.exp S i j = Real.exp (t * c) * columnP p t i j := by
    rw [heq]
    rfl
  have hpositive := Real.exp_pos (t * c)
  have hxnonneg (i j : Option A) : 0 ≤ NormedSpace.exp S i j := by
    rw [exp_entry]
    exact tsum_nonneg fun n => mul_nonneg (by positivity) (nonnegative_power S hS n i j)
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    exact nonneg_of_mul_nonneg_right (hscaled i j ▸ hxnonneg i j) hpositive
  · intro i
    have hm := exp_rowSum S (t * c) hrow i
    simp only [hscaled, ← Finset.mul_sum] at hm
    exact mul_left_cancel₀ hpositive.ne' (by simpa using hm)
  · intro i
    have htail : 0 < NormedSpace.exp S i i := by
      rw [exp_entry]
      have hs := Pi.summable.mp (Pi.summable.mp (exp_coefficients S) i) i
      rw [Summable.tsum_eq_zero_add hs]
      have hn : 0 ≤ ∑' n : ℕ, (↑(n + 1).factorial : ℝ)⁻¹ * (S ^ (n + 1)) i i :=
        tsum_nonneg fun n => mul_nonneg (by positivity) (nonnegative_power S hS (n + 1) i i)
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, Matrix.one_apply, ite_true,
        one_mul]
      linarith
    exact pos_of_mul_pos_right (hscaled i i ▸ htail) hpositive.le

private def unitRates : Params Unit :=
  ⟨fun _ _ => 0, fun _ => 1, 1, fun _ => 1⟩

private lemma unit_columns (t : ℝ) :
    columnP unitRates t none none = (1 + Real.exp (-(2 * t))) / 2 ∧
    columnP unitRates t none (some ()) = (1 - Real.exp (-(2 * t))) / 2 ∧
    columnP unitRates t (some ()) none = (1 - Real.exp (-(2 * t))) / 2 := by
  let U : Matrix (Option Unit) (Option Unit) ℝ :=
    fun i j => if i.isSome && j.isSome then -1 else 1
  let D : Matrix (Option Unit) (Option Unit) ℝ :=
    Matrix.diagonal fun i => if i.isSome then -(2 * t) else 0
  let L := (1 / 2 : ℝ) • U
  have hL (i j : Option Unit) : L i j = (1 / 2 : ℝ) * U i j := rfl
  have hright : U * L = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_option, Fintype.sum_unique]
    rcases i with _ | ⟨⟩ <;> rcases j with _ | ⟨⟩ <;>
      norm_num [hL, U, Matrix.one_apply]
  have hunit := isUnit_iff_exists_inv.mpr ⟨L, hright⟩
  have hinv := Matrix.inv_eq_right_inv hright
  have hdiag : t • augmented unitRates = U * D * L := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_option, Fintype.sum_unique]
    simp only [D, Matrix.mul_diagonal]
    rcases i with _ | ⟨⟩ <;> rcases j with _ | ⟨⟩ <;>
      norm_num [hL, U, augmented, unitRates] <;> ring
  unfold columnP
  rw [hdiag, ← hinv, Matrix.exp_conj _ _ hunit, hinv]
  unfold D
  rw [Matrix.exp_diagonal, Pi.exp_def]
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [Matrix.mul_apply, Fintype.sum_option, Fintype.sum_unique] <;>
    simp only [Matrix.mul_diagonal] <;>
    norm_num [hL, U, ← Real.exp_eq_exp_ℝ] <;> ring

private lemma convolve_point_empty {A : Type} [DecidableEq A] (f : Series A) (w : Word A) :
    convolution f (point []) w = f w := by
  unfold convolution splits
  rw [List.map_map]
  change ((List.range (w.length + 1)).map
    (fun i => f (w.take i) * point [] (w.drop i))).sum = f w
  rw [List.range_succ, List.map_append, List.sum_append]
  have hzero : ((List.range w.length).map fun i => f (w.take i) * point [] (w.drop i)).sum = 0 := by
    have hz : (List.range w.length).map (fun i => f (w.take i) * point [] (w.drop i)) =
        (List.range w.length).map (fun _ => (0 : ℝ)) := by
      apply List.map_congr_left
      intro i hi
      have hn : w.drop i ≠ [] := by
        intro h
        have hk := congrArg List.length h
        simp only [List.length_drop, List.length_nil] at hk
        have hlt := List.mem_range.mp hi
        omega
      simp [point, hn]
    rw [hz]
    simp
  rw [hzero]
  simp [point]

private lemma fold_endpoint_at_empty {A : Type} [DecidableEq A]
    (slots : Series A) (ancestor : A → Series A) (x : Word A) :
    convolveAll (slots :: x.flatMap fun a => [ancestor a, slots]) [] =
       slots [] ^ (x.length + 1) * (x.map fun a => ancestor a []).prod := by
  have hs (f g : Series A) : convolution f g [] = f [] * g [] := by
    simp [convolution, splits]
  induction x with
  | nil => simp [convolveAll, hs, point]
  | cons a x ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons,
      List.map_cons, List.prod_cons]
    change convolution slots
      (convolution (ancestor a) (convolveAll (slots :: x.flatMap fun a => [ancestor a, slots]))) [] = _
    rw [hs, hs, ih, pow_succ]
    ring

/-- The singleton-alphabet augmented endpoint kernel has a positive composition defect. -/
theorem unit_alphabet_defect :
    let p : Params Unit := ⟨fun _ _ => 0, fun _ => 1, 1, fun _ => 1⟩
    let t := Real.log 2 / 2
    endpoint p (t + t) [] [] - (∑' w, endpoint p t [] w * endpoint p t w []) =
      (17 : ℝ) / 488 := by
  let t := Real.log 2 / 2
  change endpoint unitRates (t + t) [] [] -
    (∑' w, endpoint unitRates t [] w * endpoint unitRates t w []) = _
  have he : Real.exp (-(2 * t)) = 1 / 2 := by
    rw [show -(2 * t) = -Real.log 2 by dsimp [t]; ring, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have he' : Real.exp (-(2 * (t + t))) = 1 / 4 := by
    rw [show -(2 * (t + t)) = -(2 * t) + -(2 * t) by ring, Real.exp_add, he]
    norm_num
  obtain ⟨h00, h01, h10⟩ := unit_columns t
  rw [he] at h00 h01 h10
  norm_num at h00 h01 h10
  have h00' := (unit_columns (t + t)).1
  rw [he'] at h00'
  norm_num at h00'
  have hempty (u : ℝ) (w : Word Unit) :
      endpoint unitRates u [] w =
        columnP unitRates u none none * (columnP unitRates u none (some ())) ^ w.length := by
    unfold endpoint convolveAll
    simp only [List.flatMap_nil, List.foldr_cons, List.foldr_nil, convolve_point_empty]
    congr 1
    induction w with
    | nil => simp
    | cons a w ih =>
      cases a
      simp [ih, pow_succ, mul_comm]
  have hback (w : Word Unit) :
      endpoint unitRates t w [] = (3 / 4 : ℝ) ^ (w.length + 1) * (1 / 4 : ℝ) ^ w.length := by
    unfold endpoint
    rw [fold_endpoint_at_empty]
    simp only [List.map_nil, List.prod_nil, mul_one, h00]
    congr 1
    induction w with
    | nil => simp
    | cons a w ih =>
      cases a
      simp [h10, pow_succ, mul_comm]
  simp only [hempty, h00, h01, h00', List.length_nil, pow_zero, mul_one, hback]
  let h : ℕ → ℝ := fun n => (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ n *
    ((3 / 4 : ℝ) ^ (n + 1) * (1 / 4 : ℝ) ^ n)
  change 5 / 8 - (∑' w, h ((Equiv.listUniqueEquiv Unit) w)) = _
  rw [Equiv.tsum_eq]
  have hgeom (n : ℕ) : h n = (9 / 16 : ℝ) * (3 / 64 : ℝ) ^ n := by
    simp only [h, pow_succ]
    rw [show (3 / 64 : ℝ) = (1 / 4) * ((3 / 4) * (1 / 4)) by norm_num, mul_pow, mul_pow]
    ring
  simp_rw [hgeom]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- The uniformization proposal count is a probability distribution. -/
theorem poisson_normalized (q : ℝ) (hq : 0 ≤ q) :
    (∀ n, 0 ≤ Rates.poisson q n) ∧ (∑' n, Rates.poisson q n) = 1 := by
  constructor
  · intro n
    unfold Rates.poisson
    positivity
  · have hsum : (∑' n : ℕ, q ^ n / (n.factorial : ℝ)) = Real.exp q := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
      congr 1
      funext n
      simp [div_eq_mul_inv, mul_comm]
    simp only [Rates.poisson, mul_div_assoc]
    rw [tsum_mul_left, hsum, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

end RatesChallenge
