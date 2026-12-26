module

public import FourCycleCalibration.Mixed

@[expose] public noncomputable section

open Finset

namespace FourCycleCalibration


lemma sign_zero (x : DNABase) : dnaSign 0 x = 1 := by
  simp [dnaSign,bitSign]

lemma sign_sum {E : Type} (s : DNABase) (z : E → DNABase) (edges : Finset E) :
    dnaSign s (∑ e ∈ edges, z e) = ∏ e ∈ edges, dnaSign s (z e) := by
  classical
  induction edges using Finset.induction_on with
  | empty => simp [dnaSign,bitSign]
  | @insert e edges he ih =>
    rw [sum_insert he, prod_insert he, (sign_multiplicative s 0 _ _).2, ih]

lemma sign_descendants {E : Type} [Fintype E] (cut : E → Fin 4 → Bool)
    (r : DNABase) (z : E → DNABase) (s : DNABase) (i : Fin 4) :
    dnaSign s (descendants cut r z i) =
      dnaSign s r * ∏ e, dnaSign (if cut e i then s else 0) (z e) := by
  rw [descendants, (sign_multiplicative s 0 _ _).2, sign_sum]
  congr 1
  exact prod_congr rfl fun e _ => by cases cut e i <;> simp [dnaSign,bitSign]

lemma sign_factorization {E : Type} [Fintype E] (cut : E → Fin 4 → Bool)
    (r : DNABase) (z : E → DNABase) (s : Entry) :
    quartetSign s (descendants cut r z) = ∏ e, dnaSign (active s (cut e)) (z e) := by
  simp only [quartetSign,sign_descendants,active,(sign_multiplicative _ _ _ 0).1,
    prod_mul_distrib]
  have hf (x : DNABase) : dnaSign x r ^ 2 = 1 := by
    rw [sq, ← (sign_multiplicative _ _ _ 0).1, freq_double, sign_zero]
  ring_nf
  simp only [hf, mul_one, one_mul]
  have hlast (x y w : DNABase) (e : E) :
      dnaSign (if cut e 3 then x+y+w else 0) (z e) =
      dnaSign (if cut e 3 then x else 0) (z e) *
      dnaSign (if cut e 3 then y else 0) (z e) *
      dnaSign (if cut e 3 then w else 0) (z e) := by
    cases cut e 3 <;> simp [sign_zero,(sign_multiplicative _ _ _ 0).1]
  simp only [hlast, prod_mul_distrib,mul_assoc]

/-- `lem:balanced` -/
theorem displayed_moment {E : Type} [Fintype E] [DecidableEq E] (cut : E → Fin 4 → Bool)
    (w : E → DNABase → ℝ) (r : DNABase) (s : Entry) :
    (∑ z : E → DNABase, (∏ e, w e (z e)) * quartetSign s (descendants cut r z)) =
      displayedMoment cut w s := by
  unfold displayedMoment edgeMean
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro z _
  rw [sign_factorization, prod_mul_distrib]


/-- `lem:balanced` -/
theorem representative_width {E W : Type} [Fintype E] [Fintype W]
    (cut : W → E → Fin 4 → Bool) (w : E → DNABase → ℝ) (π : W → ℝ)
    (hπ : ∀ z, 0 ≤ π z) (hπ' : ∑ z, π z = 1)
    (l : ℝ) (hl : 0 < l) (hl' : l ≤ 1) (D : ℕ)
    (hw : ∀ e, (∑ x, w e x) = 1)
    (hf : ∀ e s, s ≠ 0 → l ≤ edgeMean (w e) s)
    (hc : ∀ z s, (univ.filter fun e => active s (cut z e) ≠ 0).card ≤ D) :
    l^D ≤ width (fun s => ∑ z, π z * displayedMoment (cut z) w s) := by
  have hz (e : E) : edgeMean (w e) 0 = 1 := by simp [edgeMean,sign_zero,hw]
  apply le_inf'
  intro s _
  calc
    _ = ∑ z, π z * l^D := by rw [← sum_mul, hπ', one_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro z _
      apply mul_le_mul_of_nonneg_left _ (hπ z)
      apply (pow_le_pow_of_le_one hl.le hl' (hc z s)).trans
      unfold displayedMoment
      have hsub := prod_filter_of_ne (s := (univ : Finset E))
        (f := fun e => edgeMean (w e) (active s (cut z e)))
        (p := fun e => active s (cut z e) ≠ 0) (fun e _ h hz' => h (hz' ▸ hz e))
      rw [← hsub, ← prod_const]
      gcongr with e he
      exact hf e _ (mem_filter.mp he).2

end FourCycleCalibration
