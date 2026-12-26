import IntegerPAM.Spectral
import IntegerPAM.Dominance

noncomputable section
open scoped Matrix BigOperators
namespace IntegerPAM

/-- A strictly positive, reversible stochastic two-state matrix. -/
def witnessP : Matrix (Fin 2) (Fin 2) ℝ := !![1/4, 3/4; 3/4, 1/4]

def witnessCertificate : SpectralCertificate (Fin 2) where
  P := witnessP
  U := !![1, 1; 1, -1]
  V := !![1/2, 1/2; 1/2, -1/2]
  eigen := ![1, -1/2]
  stationary := ![1/2, 1/2]
  stationary_pos := by intro i; fin_cases i <;> norm_num
  positive := by intro i j; fin_cases i <;> fin_cases j <;> norm_num [witnessP]
  UV := by ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  VU := by ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  reconstruct := by ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [witnessP, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal]

 theorem witness_stochastic : ∀ i : Fin 2, ∑ j : Fin 2, witnessP i j = 1 := by
  intro i
  fin_cases i <;> norm_num [witnessP, Fin.sum_univ_two]

 theorem witness_reversible : ∀ i j : Fin 2,
    witnessCertificate.stationary i * witnessP i j =
      witnessCertificate.stationary j * witnessP j i := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [witnessP, witnessCertificate]

/-- The five canonical alignments of the literal strings A and AB. -/
inductive FiveAlignment
  | left | right | gapsFirst | gapsMiddle | gapsLast
  deriving DecidableEq, Fintype

def witnessLikelihood : FiveAlignment → ExpPoly
  | .left => productPoly (1/2) [(0, 0)]
      (fun ij : Fin 2 × Fin 2 => spectralTable witnessCertificate ij.1 ij.2)
  | .right => productPoly (1/2) [(0, 1)]
      (fun ij : Fin 2 × Fin 2 => spectralTable witnessCertificate ij.1 ij.2)
  | .gapsFirst | .gapsMiddle | .gapsLast =>
      productPoly (1/8) ([] : List (Fin 2 × Fin 2))
        (fun ij => spectralTable witnessCertificate ij.1 ij.2)

 theorem witness_values (n : ℕ) :
    eval (witnessLikelihood .left) n = (1 + (-1/2 : ℝ)^n)/2 ∧
    eval (witnessLikelihood .right) n = (1 - (-1/2 : ℝ)^n)/2 ∧
    eval (witnessLikelihood .gapsFirst) n = 1/8 ∧
    eval (witnessLikelihood .gapsMiddle) n = 1/8 ∧
    eval (witnessLikelihood .gapsLast) n = 1/8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [witnessLikelihood, eval_product, spectralTable, witnessCertificate,
    eval, map_sum, Fin.sum_univ_two, MonoidAlgebra.lift_single, evalHom, powerHom,
    Algebra.smul_def]
  <;> ring

/-- The upper-row A matches the later B at every odd time and the earlier A at
 every positive even time.  Every optimum, including ties, is characterized. -/
 theorem alternating_winners (m : ℕ) (a : FiveAlignment) :
    (Optimal witnessLikelihood (2*m+1) a ↔ a = .right) ∧
    (Optimal witnessLikelihood (2*m+2) a ↔ a = .left) := by
  have hu : 0 < (1/4 : ℝ)^m := pow_pos (by norm_num) m
  have hu1 : (1/4 : ℝ)^m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have ho : (-1/2 : ℝ)^(2*m+1) = -(1/2)*(1/4 : ℝ)^m := by
    rw [pow_add, pow_mul]
    norm_num
    ring
  have he : (-1/2 : ℝ)^(2*m+2) = (1/4)*(1/4 : ℝ)^m := by
    rw [pow_add, pow_mul]
    norm_num
    ring
  obtain ⟨hol, hor, hog1, hog2, hog3⟩ := witness_values (2*m+1)
  obtain ⟨hel, her, heg1, heg2, heg3⟩ := witness_values (2*m+2)
  rw [ho] at hol hor
  rw [he] at hel her
  have oddStrict : ∀ b : FiveAlignment, b ≠ .right →
      eval (witnessLikelihood b) (2*m+1) < eval (witnessLikelihood .right) (2*m+1) := by
    intro b hb
    cases b <;> simp_all only [ne_eq, not_true_eq_false] <;> linarith
  have evenStrict : ∀ b : FiveAlignment, b ≠ .left →
      eval (witnessLikelihood b) (2*m+2) < eval (witnessLikelihood .left) (2*m+2) := by
    intro b hb
    cases b <;> simp_all only [ne_eq, not_true_eq_false] <;> linarith
  constructor
  · constructor
    · intro h
      by_contra hn
      exact (not_le_of_gt (oddStrict a hn)) (h .right)
    · rintro rfl b
      by_cases hb : b = .right
      · simp [hb]
      · exact (oddStrict b hb).le
  · constructor
    · intro h
      by_contra hn
      exact (not_le_of_gt (evenStrict a hn)) (h .left)
    · rintro rfl b
      by_cases hb : b = .left
      · simp [hb]
      · exact (evenStrict b hb).le

end IntegerPAM

namespace IntegerPAM
noncomputable section

inductive Column
  | H | V | D
  deriving DecidableEq

 def consumed : List Column → ℕ × ℕ
  | [] => (0, 0)
  | .H :: rest => ((consumed rest).1 + 1, (consumed rest).2)
  | .V :: rest => ((consumed rest).1, (consumed rest).2 + 1)
  | .D :: rest => ((consumed rest).1 + 1, (consumed rest).2 + 1)

 theorem columns_length_bound (l : List Column) :
    l.length ≤ (consumed l).1 + (consumed l).2 := by
  induction l with
  | nil => simp [consumed]
  | cons c l ih => cases c <;> simp only [consumed, List.length_cons] <;> omega

/-- Exhaustiveness of the actual canonical alignment paths of A against AB. -/
 theorem canonical_words (l : List Column) (h : consumed l = (1, 2)) :
    l = [.D, .V] ∨ l = [.V, .D] ∨ l = [.H, .V, .V] ∨
      l = [.V, .H, .V] ∨ l = [.V, .V, .H] := by
  have hl : l.length ≤ 3 := by simpa [h] using columns_length_bound l
  cases l with
  | nil => simp [consumed] at h
  | cons a l =>
    cases l with
    | nil => cases a <;> simp [consumed] at h
    | cons b l =>
      cases l with
      | nil => cases a <;> cases b <;> simp_all [consumed]
      | cons c l =>
        cases l with
        | nil => cases a <;> cases b <;> cases c <;> simp_all [consumed]
        | cons d l => simp only [List.length_cons] at hl; omega

 def alignmentWord : FiveAlignment → List Column
  | .left => [.D, .V]
  | .right => [.V, .D]
  | .gapsFirst => [.H, .V, .V]
  | .gapsMiddle => [.V, .H, .V]
  | .gapsLast => [.V, .V, .H]

 theorem words_exact (l : List Column) :
    consumed l = (1, 2) ↔ ∃ a : FiveAlignment, alignmentWord a = l := by
  constructor
  · intro h
    rcases canonical_words l h with h | h | h | h | h
    · exact ⟨.left, h.symm⟩
    · exact ⟨.right, h.symm⟩
    · exact ⟨.gapsFirst, h.symm⟩
    · exact ⟨.gapsMiddle, h.symm⟩
    · exact ⟨.gapsLast, h.symm⟩
  · rintro ⟨a, rfl⟩
    cases a <;> rfl

/-- Literal H/V/D interpretation: each gap contributes 1/2, and a diagonal
matches A to the current letter (first A, then B) of the lower row. -/
 def literalWeight (n cursor : ℕ) : List Column → ℝ
  | [] => 1
  | .H :: rest => (1/2) * literalWeight n cursor rest
  | .V :: rest => (1/2) * literalWeight n (cursor + 1) rest
  | .D :: rest => eval (spectralTable witnessCertificate 0
      (if cursor = 0 then 0 else 1)) n * literalWeight n (cursor + 1) rest

 theorem literal_likelihood (a : FiveAlignment) (n : ℕ) :
    literalWeight n 0 (alignmentWord a) = eval (witnessLikelihood a) n := by
  cases a <;> simp [alignmentWord, literalWeight, witnessLikelihood, eval_product] <;> ring

end IntegerPAM
