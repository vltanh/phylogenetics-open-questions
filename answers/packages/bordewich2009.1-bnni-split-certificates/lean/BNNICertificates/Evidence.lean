module
public import BNNICertificates.Disagreement
@[expose] public noncomputable section
namespace BNNICertificates
open scoped Classical
open Finset

variable {C a b s t : Side} {F G H : Topology} {i j n : ℕ}

theorem checked_row (n : ℕ) (T W : Topology) (l : List Topology) :
    verifiedRow n T W l ↔ certificate n T W l (1/6) := by
  unfold verifiedRow certificate
  refine and_congr_right fun ne => and_congr_right fun valid => ?_
  have h : binary n W := by
    obtain ⟨V,hV⟩ := List.exists_mem_of_ne_nil l ne
    exact (valid _ hV).1
  have k : 0 < (2:ℝ)^n := by positivity
  have eq (s) : (sumGain n W l s : ℝ) =
      (2:ℝ)^n * (l.map (fun V => gain n W V (cut s))).sum := by
    rw [sumGain,Int.cast_list_sum,List.map_map,← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun V hv => ?_
    simp only [Function.comp_apply,rawGain,Int.cast_sub,scaled_score h,
      scaled_score (valid V hv).2.1,gain,mul_sub]
  apply and_congr
  · refine forall_congr' fun s => forall_congr' fun _ => ?_
    rw [← Int.cast_le (R := ℝ),Int.cast_zero,eq,mul_nonneg_iff_of_pos_left k]
  rw [← Int.cast_le (R := ℝ)]
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast,Int.cast_sum,eq,← mul_sum]
  rw [mul_left_comm (6:ℝ),mul_le_mul_iff_right₀ k]
  constructor <;> intro e <;> linarith

theorem checkedSmallCertificate (d n : ℕ) (test : Table d) (T W : Topology) (hn : n ≤ d)
    (hT : binary n T) (hW : binary n W) (hne : W ≠ T) (hd : Disjoint W T) :
    ∃ moves : List Topology, moves.length ≤ 6 ∧ certificate n T W moves (1 / 6) := by
  obtain ⟨l,len,z⟩ := test n hn T W hT hW hne hd
  exact ⟨l,len,(checked_row _ _ _ _).mp z⟩

theorem finite_equivalence (d : ℕ) :
    Table d ↔ ∀ n ≤ d, ∀ T W, binary n T → binary n W → W ≠ T → Disjoint W T →
      ∃ l : List Topology, l.length ≤ 6 ∧ certificate n T W l (1/6) := by
  simp only [Table,checked_row]

end BNNICertificates
