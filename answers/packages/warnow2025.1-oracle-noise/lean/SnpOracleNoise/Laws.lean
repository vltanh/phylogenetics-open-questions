module
public import SnpOracleNoise.Models
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SnpOracleNoise
open Finset Filter
open scoped Classical

private lemma row_mass (u : ℝ) (a : Nucleotide) : ∑ b, kernel u a b = 1 := by
  have ker (b) : kernel u a b = u/4 + if a = b then 1-u else 0 := by
    unfold kernel
    split <;> ring
  simp_rw [ker]
  simp [sum_add_distrib, Nucleotide]
  ring

private lemma positive_entry (u : ℝ) (hu : 0 < u) (hu' : u ≤ 1)
    (r a : Nucleotide) : 0 < kernel u r a := by
  unfold kernel
  split <;> linarith

private lemma positive_history (alt : Bool) (t l : ℝ) (ht : 0 < t) (ht' : t ≤ 1)
    (hl : 0 ≤ l) (hl' : l < 1) (r a b : Nucleotide) (x : Pattern) :
    0 < history alt t l r a b x := by
  have h (a) := positive_entry t ht ht' r a
  have j (i) := positive_entry (1-l) (by linarith) (by linarith) (parent alt a b i) (x i)
  unfold history
  exact mul_pos (mul_pos (mul_pos (by norm_num) (h a)) (h b)) (prod_pos fun i _ => j i)

theorem raw_normalized (alt : Bool) (t l : ℝ) :
    ∑ x, rawMass alt t l x = 1 := by
  have hist (r a b : Nucleotide) :
      ∑ x, history alt t l r a b x = 1/4 * kernel t r a * kernel t r b := by
    unfold history
    rw [← mul_sum, ← Fintype.prod_sum (κ := fun _ : Fin 4 => Nucleotide)
      (fun i => kernel (1-l) (parent alt a b i))]
    simp [row_mass]
  have sum_b (r a : Nucleotide) :
      ∑ x, ∑ b, history alt t l r a b x = 1/4 * kernel t r a := by
    rw [sum_comm]
    simp_rw [hist]
    rw [← mul_sum, row_mass, mul_one]
  have sum_a (r : Nucleotide) :
      ∑ x, ∑ a, ∑ b, history alt t l r a b x = 1/4 := by
    rw [sum_comm]
    simp_rw [sum_b]
    rw [← mul_sum, row_mass, mul_one]
  unfold rawMass
  rw [sum_comm]
  simp_rw [sum_a]
  norm_num [Nucleotide]

theorem snp_range (alt : Bool) (t l : ℝ) (ht : 0 < t) (ht' : t ≤ 1)
    (hl : 0 ≤ l) (hl' : l < 1) (x : Pattern) :
    0 < rawMass alt t l x ∧ 0 ≤ genuineMass alt t l x ∧
      genuineMass alt t l x ≤ rawMass alt t l x := by
  have pos := positive_history alt t l ht ht' hl hl'
  unfold rawMass genuineMass
  refine ⟨sum_pos (fun r _ => sum_pos (fun a _ => sum_pos
    (fun b _ => pos r a b x) univ_nonempty) univ_nonempty) univ_nonempty, ?_, ?_⟩
  · refine sum_nonneg fun r _ => sum_nonneg fun a _ => sum_nonneg fun b _ => ?_
    split
    · exact (pos r a b x).le
    · exact le_rfl
  · refine sum_le_sum fun r _ => sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    split
    · exact le_rfl
    · exact (pos r a b x).le

theorem observed_law (alt : Bool) (t l : ℝ) (ht : 0 < t) (ht' : t ≤ 1)
    (hl : 0 ≤ l) (hl' : l < 1) (f : Pattern → ℝ) (hf : admissibleOracle 1 f) :
    isLaw (observedMass alt t l f) := by
  constructor
  · rintro ⟨x,y⟩
    obtain ⟨_,lo,hi⟩ := snp_range alt t l ht ht' hl hl' x
    obtain ⟨a,b⟩ := hf x
    cases y <;> simp only [observedMass, Bool.false_eq_true, ite_false, ite_true]
    · linarith [mul_le_mul_of_nonneg_right b (sub_nonneg.mpr hi)]
    · exact add_nonneg lo (mul_nonneg a (sub_nonneg.mpr hi))
  · rw [Fintype.sum_prod_type, ← raw_normalized alt t l]
    refine sum_congr rfl fun x _ => ?_
    simp [observedMass]

end SnpOracleNoise
