module

public import FourCycleCalibration.GlobalDefs

@[expose] public noncomputable section

open Finset

namespace FourCycleCalibration


lemma freq_double (a : DNABase) : a+a = 0 := by
  exact (by decide : ∀ x : DNABase, x+x = 0) a

/-- `lem:balanced` -/
theorem sign_multiplicative (s t x y : DNABase) :
    dnaSign (s+t) x = dnaSign s x * dnaSign t x ∧
    dnaSign s (x+y) = dnaSign s x * dnaSign s y := by
  have h₁ : ∀ s t x : DNABase, (s+t).1*x.1 + (s+t).2*x.2 =
      (s.1*x.1 + s.2*x.2) + (t.1*x.1 + t.2*x.2) := by decide
  have h₂ : ∀ s x y : DNABase, s.1*(x+y).1 + s.2*(x+y).2 =
      (s.1*x.1 + s.2*x.2) + (s.1*y.1 + s.2*y.2) := by decide
  have h (a b : Bit) : bitSign (a+b) = bitSign a * bitSign b := by
    fin_cases a <;> fin_cases b <;> norm_num [bitSign]
  unfold dnaSign
  rw [h₁, h₂]
  exact ⟨h _ _,h _ _⟩

lemma unary_cancel (a b c : DNABase) (f g h : DNABase → ℝ)
    (F : DNABase → DNABase → ℝ) (hab : a+b=c) :
    delta a b c (fun i j => F i j + f i + g j + h (i+j)) = delta a b c F := by
  simp only [delta, freq_double, zero_add, add_zero, add_comm b a, hab]
  ring

/-- `thm:mixed` -/
theorem mixed_bridge_zero (a b c : DNABase) (hab : a+b=c) (flip : Bool)
    (F : Sweep) (U V : DNABase → DNABase → ℝ)
    (hF : ∀ s t r, F s t r = U s r + V t r) :
    mixed a b c flip F = 0 := by
  simp only [mixed, delta, hF, sum_add_distrib]
  cases flip <;> simp only [Bool.false_eq_true, ↓reduceIte, freq_double, zero_add,
    add_zero, add_comm b a, hab] <;> ring

lemma shifted_sweep (i j : DNABase) (F : Sweep) (L R : DNABase → DNABase → ℝ)
    (hF : ∀ s t r, F s t r = L s t + R (s+t) (s+r)) :
    ∑ r, F i j r = 4 * L i j + ∑ z, R (i+j) z := by
  simp only [hF, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  rw [show Fintype.card DNABase = 4 by decide, ← Equiv.sum_comp (Equiv.addLeft i) (R (i+j))]
  norm_num

/-- `thm:mixed` -/
theorem mixed_endpoint (a b c : DNABase) (hab : a+b=c) (flip : Bool)
    (F : Sweep) (L R : DNABase → DNABase → ℝ)
    (T : DNABase → DNABase → ℝ) (f g h : DNABase → ℝ)
    (hF : ∀ s t r, F s t r = L s t + R (s+t) (s+r))
    (hL : ∀ i j, L i (if flip then i+j else j) = T i j + f i + g j + h (i+j)) :
    mixed a b c flip F = 4 * delta a b c T := by
  let U (x : DNABase) := ∑ z, R x z
  have hsum (i j : DNABase) : (∑ r, F i (if flip then i+j else j) r) =
      4 * (T i j + f i + g j + h (i+j)) + U (if flip then j else i+j) := by
    rw [shifted_sweep i _ F L R hF, hL]
    cases flip <;> simp [U, ← add_assoc, freq_double]
  unfold mixed
  rw [← unary_cancel a b c f g h T hab]
  simp only [delta, hsum]
  cases flip <;> simp only [Bool.false_eq_true, ↓reduceIte, freq_double, zero_add,
    add_zero, add_comm b a, hab] <;> ring

end FourCycleCalibration
