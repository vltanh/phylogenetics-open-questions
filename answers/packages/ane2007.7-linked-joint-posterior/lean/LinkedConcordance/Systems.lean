module

public import LinkedConcordance.Defs

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace LinkedConcordance


variable {V : Type*} [Fintype V]

lemma substochastic_mul (p q : Matrix V V ℝ) (hp : substochastic p) (hq : substochastic q) :
    substochastic (p * q) := by
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (hp.1 i l) (hq.1 l j)
  · simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    exact le_trans (Finset.sum_le_sum fun j _ => by
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (hp.1 i j) (hq.2 j)) (hp.2 i)

lemma substochastic_vec {p : Matrix V V ℝ} (hp : substochastic p)
    (v : V → ℝ) {r : ℝ} (hv : ∀ j, |v j| ≤ r) (i : V) :
    |p.mulVec v i| ≤ r := by
  have hr := (abs_nonneg (v i)).trans (hv i)
  unfold Matrix.mulVec dotProduct
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  calc
    _ ≤ ∑ j, p i j * r := Finset.sum_le_sum fun j _ => by
      rw [abs_mul, abs_of_nonneg (hp.1 i j)]
      exact mul_le_mul_of_nonneg_left (hv j) (hp.1 i j)
    _ ≤ r := by rw [← Finset.sum_mul]; exact mul_le_of_le_one_left hr (hp.2 i)

variable [DecidableEq V]

lemma substochastic_pow {p : Matrix V V ℝ} (hp : substochastic p) (b : ℕ) :
    substochastic (p ^ b) := by
  induction b with
  | zero =>
    simp only [pow_zero, substochastic, Matrix.one_apply]
    exact ⟨fun i j => by split <;> norm_num, fun i => by simp⟩
  | succ b ih =>
    rw [pow_succ]
    exact substochastic_mul _ _ ih hp

/-- `lem:transient` A route of positive mass to a deficient row gives a contracting power. -/
theorem rank_transient (p : Matrix V V ℝ) (hp : substochastic p) (rank : V → ℕ)
    (hdecrease : ∀ i, (∑ j, p i j) < 1 ∨ ∃ j, 0 < p i j ∧ rank j < rank i) :
    ∃ b : ℕ, ∃ r : ℝ, r < 1 ∧ ∀ i, ∑ j, (p ^ b) i j ≤ r := by
  have rows : ∀ b : ℕ, ∀ i, rank i < b → ∑ j, (p ^ b) i j < 1 := by
    intro b
    induction b with
    | zero => exact fun i h => by omega
    | succ b ih =>
      intro i hi
      rw [pow_succ']
      simp only [Matrix.mul_apply]
      rw [Finset.sum_comm]
      have hle : ∀ l ∈ Finset.univ, ∑ j, p i l * (p ^ b) l j ≤ p i l := fun l _ => by
        rw [← Finset.mul_sum]
        exact mul_le_of_le_one_right (hp.1 i l) ((substochastic_pow hp b).2 l)
      rcases hdecrease i with h | ⟨j, hj, hj'⟩
      · exact lt_of_le_of_lt (Finset.sum_le_sum hle) h
      · refine lt_of_lt_of_le (Finset.sum_lt_sum hle ⟨j, Finset.mem_univ _, ?_⟩) (hp.2 i)
        rw [← Finset.mul_sum]
        exact mul_lt_of_lt_one_right hj (ih j (by omega))
  cases isEmpty_or_nonempty V with
  | inl h => exact ⟨0, 0, zero_lt_one, fun i => isEmptyElim i⟩
  | inr h =>
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ rank Finset.univ_nonempty
    let b := rank i + 1
    obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ
      (fun j => ∑ l, (p ^ b) j l) Finset.univ_nonempty
    exact ⟨b, _, rows b j (Nat.lt_succ_of_le (hi j (Finset.mem_univ _))), fun k =>
      hj k (Finset.mem_univ _)⟩

/-- `lem:transient` The finite transient system satisfies a comparison principle. -/
theorem solution_nonneg (p : Matrix V V ℝ) (hp : substochastic p)
    (htransient : ∃ b : ℕ, ∃ r : ℝ, r < 1 ∧ ∀ i, ∑ j, (p ^ b) i j ≤ r)
    (f : V → ℝ) (hf : ∀ i, ∑ j, p i j * f j ≤ f i) (i : V) : 0 ≤ f i := by
  have hpow : ∀ b : ℕ, ∀ j, (p ^ b).mulVec f j ≤ f j := by
    intro b
    induction b with
    | zero => simp
    | succ b ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      exact fun j => le_trans (Finset.sum_le_sum fun l _ =>
        mul_le_mul_of_nonneg_left (ih l) (hp.1 j l)) (hf j)
  obtain ⟨b, r, hr, hb⟩ := htransient
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ f ⟨i, Finset.mem_univ _⟩
  by_contra! hi
  have hjneg := lt_of_le_of_lt (hj i (Finset.mem_univ _)) hi
  apply lt_irrefl (f j)
  calc
    _ = 1 * f j := (one_mul _).symm
    _ < (∑ l, (p ^ b) j l) * f j := mul_lt_mul_of_neg_right ((hb j).trans_lt hr) hjneg
    _ ≤ (p ^ b).mulVec f j := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_left (hj l hl)
        ((substochastic_pow hp b).1 j l)
    _ ≤ _ := hpow b j

/-- `thm:absorption` Every payoff has a unique solution in a transient substochastic system. -/
theorem root_system_unique {U : Type*} [Fintype U] [DecidableEq U]
    (p : Matrix U U ℝ) (exit : U → ℝ) (hp : substochastic p)
    (htransient : ∃ b : ℕ, ∃ r : ℝ, r < 1 ∧
      ∀ i, ∑ j, (p ^ b) i j ≤ r) :
    ∃! f : U → ℝ, ∀ i, f i = exit i + ∑ j, p i j * f j := by
  have hinj : Function.Injective (Matrix.toLin' (1 - p)) := by
    intro f g h
    have heq : ∀ i, f i - g i = ∑ j, p i j * (f j - g j) := by
      have hz := map_sub (Matrix.toLin' (1 - p)) f g
      rw [h, sub_self, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
        sub_eq_zero] at hz
      exact fun i => congrFun hz i
    funext i
    apply sub_eq_zero.mp
    refine le_antisymm ?_ (solution_nonneg p hp htransient
      (fun l => f l - g l) (fun l => (heq l).ge) i)
    apply neg_nonneg.mp
    apply solution_nonneg p hp htransient (fun l => -(f l - g l)) _ i
    intro l
    simp only [mul_neg, Finset.sum_neg_distrib, heq l]
    exact le_rfl
  have iff' (f : U → ℝ) : (∀ i, f i = exit i + ∑ j, p i j * f j) ↔
      Matrix.toLin' (1 - p) f = exit := by
    rw [Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec, funext_iff]
    exact forall_congr' fun i => (sub_eq_iff_eq_add).symm
  obtain ⟨f, hf⟩ := LinearMap.surjective_of_injective hinj exit
  exact ⟨f, (iff' f).mpr hf, fun g hg => hinj (((iff' g).mp hg).trans hf.symm)⟩

end LinkedConcordance
