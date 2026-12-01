import Mathlib

/-!
A trace-zero element is recovered from the square of its translate by one.
This is the primitive-element step in the radial-fold degree induction.
-/

noncomputable section

open Polynomial IntermediateField Module

namespace VistalDegree

variable {K L : Type*} [Field K] [CharZero K] [Field L]
  [Algebra K L] [FiniteDimensional K L]

/-- In characteristic zero, a trace-zero element belongs to every intermediate
field containing `(1 + b)^2`.  The proof computes the relative quadratic trace
if `b` were outside that field, and then uses transitivity of trace. -/
theorem mem_of_trace_zero_of_translate_sq_mem (b : L)
    (hb : Algebra.trace K L b = 0) (F : IntermediateField K L)
    (hsq : (1 + b) ^ 2 ∈ F) : b ∈ F := by
  classical
  by_contra hnot
  let c : F := ⟨(1 + b) ^ 2, hsq⟩
  let p : F[X] := (X + C 1) ^ 2 - C c
  have hpdeg : p.natDegree = 2 := by
    simp [p, natDegree_pow]
  have hpexpand : p = X ^ 2 + C (2 : F) * X + C (1 - c) := by
    dsimp [p]
    simp only [map_sub, map_one, map_ofNat]
    ring
  have hpmonic : p.Monic := by
    change p.coeff p.natDegree = 1
    rw [hpdeg, hpexpand]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  have hroot : aeval b p = 0 := by
    dsimp [p]
    simp only [map_sub, map_pow, map_add, aeval_X, aeval_C, map_one]
    change (b + 1) ^ 2 - (1 + b) ^ 2 = 0
    ring
  have hint : IsIntegral F b := IsIntegral.of_finite F b
  have hmin2 : 2 ≤ (minpoly F b).natDegree := by
    apply (minpoly.two_le_natDegree_iff hint).2
    rintro ⟨r, hr⟩
    apply hnot
    exact hr ▸ r.property
  have hpmin : p = minpoly F b :=
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hpmonic
      (minpoly.dvd F b hroot) (by simpa only [hpdeg] using hmin2)
  have hpnext : p.nextCoeff = (2 : F) := by
    rw [nextCoeff_of_natDegree_pos (by omega), hpdeg, hpexpand]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  have hrel : Algebra.trace F L b =
      (finrank F⟮b⟯ L : F) * (-2) := by
    rw [trace_eq_finrank_mul_minpoly_nextCoeff, ← hpmin, hpnext]
  have hrelmap : Algebra.trace F L b =
      algebraMap K F ((finrank F⟮b⟯ L : K) * (-2)) := by
    rw [hrel, map_mul, map_natCast, map_neg, map_ofNat]
  have ht : Algebra.trace K L b =
      (finrank K F : K) * ((finrank F⟮b⟯ L : K) * (-2)) := by
    rw [← Algebra.trace_trace (S := F), hrelmap, Algebra.trace_algebraMap]
    simp only [nsmul_eq_mul]
  have hleft : (finrank K F : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (finrank_pos : 0 < finrank K F))
  have hright : (finrank F⟮b⟯ L : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (finrank_pos : 0 < finrank F⟮b⟯ L))
  have hnonzero : (finrank K F : K) * ((finrank F⟮b⟯ L : K) * (-2)) ≠ 0 :=
    mul_ne_zero hleft (mul_ne_zero hright (by norm_num))
  exact hnonzero (ht.symm.trans hb)

/-- Translating a trace-zero element by one and squaring preserves its simple
field extension.  In particular, the translate-square remains primitive. -/
theorem adjoin_translate_sq_eq (b : L) (hb : Algebra.trace K L b = 0) :
    K⟮(1 + b) ^ 2⟯ = K⟮b⟯ := by
  apply le_antisymm
  · apply adjoin_simple_le_iff.mpr
    exact pow_mem (add_mem (one_mem _) (mem_adjoin_simple_self K b)) 2
  · apply adjoin_simple_le_iff.mpr
    exact mem_of_trace_zero_of_translate_sq_mem b hb _
      (mem_adjoin_simple_self K ((1 + b) ^ 2))

/-- The form used at each step of the concrete radical tower. -/
theorem adjoin_translate_sq_eq_top (b : L) (hb : Algebra.trace K L b = 0)
    (hgen : K⟮b⟯ = ⊤) : K⟮(1 + b) ^ 2⟯ = ⊤ := by
  rw [adjoin_translate_sq_eq b hb, hgen]

end VistalDegree

end
