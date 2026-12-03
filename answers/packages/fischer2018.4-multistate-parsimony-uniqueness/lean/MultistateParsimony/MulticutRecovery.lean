import MultistateParsimony.MulticutSingleton
import MultistateParsimony.Relabel

namespace MultistateParsimony

universe u v w
open Finset
variable {α : Type u} [Fintype α] [DecidableEq α]

/-- Nonempty complementary sides exclude the full side. -/
theorem proper_splits_nontrivial (S : SplitSystem α) (hp : ProperSplits S) :
    ∀ A ∈ S, A.Nonempty ∧ A ≠ univ := by
  intro A hA
  refine ⟨(hp A hA).1,?_⟩
  intro he
  obtain ⟨x,hx⟩ := (hp A hA).2
  simp [complement,he] at hx

/-- Distinct alphabet labels assigned to the actual blocks of a partition.
This counts injections, so unused alphabet states are allowed. -/
theorem partition_labelling_count (P : Finset (Finset α)) (r : ℕ) :
    Fintype.card (P ↪ Fin r) = r.descFactorial P.card := by
  simp only [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_coe]

theorem binary_partition_labelling_count (P : Finset (Finset α))
    (hP : P.card = 2) (r : ℕ) :
    Fintype.card (P ↪ Fin r) = r * (r - 1) := by
  rw [partition_labelling_count,hP]
  simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.sub_zero,mul_one]
  ring

theorem ternary_partition_labelling_count (P : Finset (Finset α))
    (hP : P.card = 3) (r : ℕ) :
    Fintype.card (P ↪ Fin r) = r * (r - 1) * (r - 2) := by
  rw [partition_labelling_count,hP]
  simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.sub_zero,mul_one]
  ring

/-- Recovery for the exact minimum edge-multicut objective. Every score is
defined by an unrestricted minimum over displayed cuts. The hypotheses concern
only the split systems, their ranks, and the five-taxon finite endpoint. -/
theorem multicut_recovery (S U : SplitSystem α) (r : ℕ) (hr : 3 ≤ r)
    (htS : TerminalComplete S) (htU : TerminalComplete U)
    (hcS : ComplementClosed S) (hcU : ComplementClosed U)
    (hpS : ProperSplits S) (hpU : ProperSplits U)
    (hS : PairwiseCompatible S) (hU : PairwiseCompatible U)
    (hn : 5 ≤ Fintype.card α) (hrank : S.card = U.card) (hne : S ≠ U)
    (hdeck : (deck S).card = (deck U).card)
    (hfive : Fintype.card α = 5 →
      2 * (missing S U).card ≤ (witnesses U S).card) :
    0 < multicutLabelledDifference S U r := by
  classical
  obtain ⟨s,hsb,htb,hst,htt⟩ :=
    multicut_local_scores S U htS htU hcS hcU hpS hpU hS hU
  have hi := missing_internal_of_terminals S U htS (proper_splits_nontrivial U hpU)
  have hd := missing_positive_of_equal_rank S U hrank hne
  have h := multistate_recovery_local s r hr hS hn hi hd hdeck hfive
  simpa only [localLabelledDifference,sourceBinaryColumns,sourceTernaryColumns,
    hsb,htb,hst,htt,multicutLabelledDifference] using h

/-- For six or more taxa the generic counting inequality suffices, so no
five-taxon representation or certificate is needed. -/
theorem multicut_recovery_six (S U : SplitSystem α) (r : ℕ) (hr : 3 ≤ r)
    (htS : TerminalComplete S) (htU : TerminalComplete U)
    (hcS : ComplementClosed S) (hcU : ComplementClosed U)
    (hpS : ProperSplits S) (hpU : ProperSplits U)
    (hS : PairwiseCompatible S) (hU : PairwiseCompatible U)
    (hn : 6 ≤ Fintype.card α) (hrank : S.card = U.card) (hne : S ≠ U)
    (hdeck : (deck S).card = (deck U).card) :
    0 < multicutLabelledDifference S U r := by
  apply multicut_recovery S U r hr htS htU hcS hcU hpS hpU hS hU
    (by omega) hrank hne hdeck
  intro hfive
  omega

end MultistateParsimony
