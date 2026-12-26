module
public import Decoding.Modes
public import Decoding.Matched
public import Decoding.Given

@[expose] public noncomputable section
namespace Decoding
open Modes

private lemma block_coordinate {b : ℕ} (i : Fin b) (z : Bool) (f : Bool → ℝ) :
    mean (blockLaw b z) (fun x => f (x i)) =
      matchProb z * f true + (1 - matchProb z) * f false := by
  let φ (j : Fin b) (x : Bool) : ℝ :=
    (if x then matchProb z else 1 - matchProb z) * (if i = j then f x else 1)
  have marginal (j : Fin b) :
      (∑ x, φ j x) =
        if i = j then matchProb z * f true + (1 - matchProb z) * f false else 1 := by
    by_cases h : i = j <;> simp [φ, h]
  have prod := Fintype.prod_sum (κ := fun _ : Fin b => Bool) φ
  simp only [marginal, Finset.prod_ite_eq, Finset.mem_univ, ite_true] at prod
  rw [mean_block, prod]
  simp only [φ, Finset.prod_mul_distrib, Finset.prod_ite_eq, Finset.mem_univ, ite_true]

private lemma block_order {b : ℕ} {z : Bool} {f g : (Fin b → Bool) → ℝ}
    (le : ∀ x, f x ≤ g x) : mean (blockLaw b z) f ≤ mean (blockLaw b z) g := by
  rw [mean_block, mean_block]
  apply Finset.sum_le_sum
  intro x _
  refine mul_le_mul_of_nonneg_left (le x) (Finset.prod_nonneg ?_)
  intro i _
  cases z <;> cases h : x i <;> norm_num [matchProb]

private lemma trace_integral (b m : ℕ) (δ : ℝ) (start : Bool) (f : List (Fin b → Bool) → ℝ) :
    mean (traceLaw b δ (m + 1) start) f =
      mean (step δ start) fun z => mean (blockLaw b z) fun x =>
        mean (traceLaw b δ m z) fun xs => f (x :: xs) := by
  simp only [traceLaw, mean_bind, mean_atom]

private lemma trace_unit (b m : ℕ) (δ : ℝ) (start : Bool) (blocks : 1 ≤ b) :
    mean (traceLaw b δ m start) (fun _ => 1) = 1 := by
  have unit (z : Bool) : mean (blockLaw b z) (fun _ => 1) = 1 := by
    simpa using block_coordinate (⟨0,blocks⟩ : Fin b) z (fun _ => 1)
  induction m generalizing start with
  | zero => rw [traceLaw, mean_atom]
  | succ m ih =>
    simp only [trace_integral, ih, unit, mean_step]
    ring

private lemma trace_order (b m : ℕ) (δ : ℝ) (start : Bool)
    (positive : 0 < δ) (small : δ < 1/2)
    (f g : List (Fin b → Bool) → ℝ) (le : ∀ x, f x ≤ g x) :
    mean (traceLaw b δ m start) f ≤ mean (traceLaw b δ m start) g := by
  induction m generalizing start f g with
  | zero => rw [traceLaw, mean_atom, mean_atom]; exact le []
  | succ m ih =>
    rw [trace_integral, trace_integral, mean_step, mean_step]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by linarith : 0 ≤ 1 - δ))
      (mul_le_mul_of_nonneg_left ?_ positive.le)
    all_goals
      apply block_order
      intro x
      exact ih _ (fun xs => f (x :: xs)) (fun xs => g (x :: xs)) fun xs => le _

private def tilt {b : ℕ} (i : Fin b) (bits : List (Fin b → Bool)) : ℝ :=
  (60/49 : ℝ)^bits.length / (60/49 : ℝ)^(2 * (bits.filter fun x => x i).length)

private def factor (x : Bool) : ℝ := if x then 49/60 else 60/49

private lemma tilt_cons {b : ℕ} (i : Fin b) (x : Fin b → Bool) (xs : List (Fin b → Bool)) :
    tilt i (x :: xs) = factor (x i) * tilt i xs := by
  cases h : x i <;> simp [tilt, factor, h, mul_add, pow_succ] <;> ring

private lemma factor_expectation (z : Bool) :
    0 ≤ matchProb z * factor true + (1 - matchProb z) * factor false ∧
    matchProb z * factor true + (1 - matchProb z) * factor false ≤ 49/100 + 24/49 := by
  cases z <;> norm_num [factor,matchProb]

private lemma pull_mul {A : Type} (d : Dist A) (c : ℝ) (f : A → ℝ) :
    mean d (fun x => c * f x) = c * mean d f := by
  induction d with
  | nil => simp [mean]
  | cons a d ih =>
    obtain ⟨x,w⟩ := a
    unfold mean at ih ⊢
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]
    ring

private lemma block_multiplier {b : ℕ} (i : Fin b) (z : Bool) (v : ℝ) :
    mean (blockLaw b z) (fun x => factor (x i) * v) =
      (matchProb z * factor true + (1 - matchProb z) * factor false) * v := by
  rw [block_coordinate i z (fun y => factor y * v)]
  ring

private lemma tilt_expectation {b : ℕ} (i : Fin b) (m : ℕ) (δ : ℝ) (start : Bool)
    (positive : 0 < δ) (small : δ < 1/2) :
    mean (traceLaw b δ m start) (tilt i) ≤ (49/100 + 24/49 : ℝ)^m := by
  induction m generalizing start with
  | zero => simp [traceLaw,mean_atom,tilt]
  | succ m ih =>
    rw [trace_integral]
    simp only [tilt_cons, pull_mul, block_multiplier]
    have bound (z : Bool) :
        (matchProb z * factor true + (1 - matchProb z) * factor false) *
          mean (traceLaw b δ m z) (tilt i) ≤ (49/100 + 24/49 : ℝ)^(m+1) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left (ih z) (factor_expectation z).1 |>.trans
        (mul_le_mul_of_nonneg_right (factor_expectation z).2 (by positivity))
    rw [mean_step]
    exact (add_le_add (mul_le_mul_of_nonneg_left (bound start) (by linarith : 0 ≤ 1 - δ))
      (mul_le_mul_of_nonneg_left (bound (!start)) positive.le)).trans (by ring_nf; exact le_rfl)

private lemma subtract_sum {b : ℕ} {A : Type} (d : Dist A) (f : Fin b → A → ℝ) :
    mean d (fun x => 1 - ∑ i, f i x) = mean d (fun _ => 1) - ∑ i, mean d (f i) := by
  induction d with
  | nil => simp [mean]
  | cons a d ih =>
    obtain ⟨x,w⟩ := a
    unfold mean at ih ⊢
    simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring

private lemma indicator_bound {b : ℕ} (P : List (Fin b → Bool) → Prop)
    (h : ∀ bits, (∀ i : Fin b, bits.length < 2 * (bits.filter (fun z => z i)).length) → P bits)
    (bits : List (Fin b → Bool)) [Decidable (P bits)] :
    1 - ∑ i, tilt i bits ≤ if P bits then 1 else 0 := by
  have nonneg (i : Fin b) : 0 ≤ tilt i bits := by unfold tilt; positivity
  split
  · exact sub_le_self _ (Finset.sum_nonneg fun i _ => nonneg i)
  · rename_i fail
    obtain ⟨i, hi⟩ := not_forall.mp (mt (h bits) fail)
    have witness : 1 ≤ tilt i bits := by
      unfold tilt
      exact (one_le_div (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) (le_of_not_gt hi))
    exact sub_nonpos.mpr (witness.trans
      (Finset.single_le_sum (f := fun j => tilt j bits) (fun j _ => nonneg j) (Finset.mem_univ i)))

theorem majorityMass (b m : ℕ) (δ : ℝ) (start : Bool) (blocks : 1 ≤ b) (sites : 1 ≤ m)
    (positive : 0 < δ) (small : δ < 1/2) (P : List (Fin b → Bool) → Prop)
    (h : ∀ bits, (∀ i : Fin b, bits.length < 2 * (bits.filter (fun z => z i)).length) → P bits) :
    1 - (b : ℝ) * (49/50 : ℝ)^m ≤ mass (traceLaw b δ m start) P := by
  classical
  have decay : (49/100 + 24/49 : ℝ)^m < (49/50 : ℝ)^m :=
    pow_lt_pow_left₀ (by norm_num) (by norm_num) (Nat.ne_of_gt sites)
  unfold mass
  apply le_trans _ (trace_order b m δ start positive small
    (fun xs => 1 - ∑ i, tilt i xs) _ (fun xs => indicator_bound P h xs))
  rw [subtract_sum, trace_unit b m δ start blocks]
  apply sub_le_sub_left
  calc
    _ ≤ ∑ _ : Fin b, (49/50 : ℝ)^m := Finset.sum_le_sum fun i _ =>
      (tilt_expectation i m δ start positive small).trans decay.le
    _ = _ := by simp

theorem majorityExp (b m : ℕ) (δ : ℝ) (start : Bool) (blocks : 1 ≤ b) (sites : 1 ≤ m)
    (positive : 0 < δ) (small : δ < 1/2) (P : List (Fin b → Bool) → Prop)
    (h : ∀ bits, (∀ i : Fin b, bits.length < 2 * (bits.filter (fun z => z i)).length) → P bits) :
    1 - (b : ℝ) * Real.exp (-(m : ℝ)/50) ≤ mass (traceLaw b δ m start) P := by
  apply le_trans _ (majorityMass b m δ start blocks sites positive small P h)
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [show -(m : ℝ) / 50 = (m : ℝ) * (-1/50) by ring, Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-1/50)]) m

private lemma fixed_integral (b : ℕ) (z : Bool) (zs : List Bool) (f : List (Fin b → Bool) → ℝ) :
    mean (fixedTrace b (z :: zs)) f =
      mean (blockLaw b z) fun x => mean (fixedTrace b zs) fun xs => f (x :: xs) := by
  simp only [fixedTrace, mean_bind, mean_atom]

private lemma fixed_unit (b : ℕ) (zs : List Bool) (blocks : 1 ≤ b) :
    mean (fixedTrace b zs) (fun _ => 1) = 1 := by
  induction zs with
  | nil => rw [fixedTrace, mean_atom]
  | cons z zs ih =>
    simp only [fixed_integral, ih]
    simpa using block_coordinate (⟨0,blocks⟩ : Fin b) z (fun _ => 1)

private lemma fixed_order (b : ℕ) (zs : List Bool)
    (f g : List (Fin b → Bool) → ℝ) (le : ∀ x, f x ≤ g x) :
    mean (fixedTrace b zs) f ≤ mean (fixedTrace b zs) g := by
  induction zs generalizing f g with
  | nil => rw [fixedTrace, mean_atom, mean_atom]; exact le []
  | cons z zs ih =>
    rw [fixed_integral, fixed_integral]
    apply block_order
    intro x
    exact ih (fun xs => f (x :: xs)) (fun xs => g (x :: xs)) fun xs => le _

private lemma fixed_tilt {b : ℕ} (i : Fin b) (zs : List Bool) :
    mean (fixedTrace b zs) (tilt i) ≤ (49/100 + 24/49 : ℝ)^zs.length := by
  induction zs with
  | nil => simp [fixedTrace,mean_atom,tilt]
  | cons z zs ih =>
    rw [fixed_integral]
    simp only [tilt_cons, pull_mul, block_multiplier, List.length_cons, pow_succ']
    exact (mul_le_mul_of_nonneg_left ih (factor_expectation z).1).trans
      (mul_le_mul_of_nonneg_right (factor_expectation z).2 (by positivity))

/-- A uniform bound conditional on any given mode trajectory. -/
theorem conditionalSuccess (b : ℕ) (zs : List Bool) (blocks : 1 ≤ b) :
    1 - (b : ℝ) * (4801/4900 : ℝ)^zs.length ≤ mass (fixedTrace b zs) (fun bits =>
      let trace := bits.map asAlignment
      let B := asAlignment (fun _ : Fin b => true)
      IsDecoder (blockRows b) trace B ∧
      ∀ A, IsDecoder (blockRows b) trace A → mismatch A B = 0) := by
  classical
  unfold mass
  apply le_trans _ (fixed_order b zs (fun xs => 1 - ∑ i, tilt i xs) _
    (fun xs => @indicator_bound _ _ (matchedPath blocks) xs (Classical.propDecidable _)))
  rw [subtract_sum, fixed_unit b zs blocks, show (4801/4900 : ℝ) = 49/100 + 24/49 by norm_num]
  apply sub_le_sub_left
  calc
    _ ≤ ∑ _ : Fin b, (49/100 + 24/49 : ℝ)^zs.length :=
      Finset.sum_le_sum fun i _ => fixed_tilt i zs
    _ = _ := by simp

end Decoding
