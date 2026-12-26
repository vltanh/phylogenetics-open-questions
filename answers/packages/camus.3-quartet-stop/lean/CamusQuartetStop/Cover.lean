module
public import CamusQuartetStop.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace CamusQuartetStop
open Finset Filter
open scoped Classical

theorem lower_bound_and_saturation {E Q : Type*} [DecidableEq E] [DecidableEq Q]
    (edges : Finset E) (compatible : Finset E → Prop) [DecidablePred compatible]
    (gain : E → Finset Q) (certified trueGain : Finset Q)
    (hempty : compatible ∅) (hsub : certified ⊆ trueGain) (F : Finset E)
    (hF : F ⊆ edges) (hcompatible : compatible F) (hcovers : covers gain F trueGain) :
    coverBudget edges compatible gain certified ≤ coverBudget edges compatible gain trueGain ∧
    coverBudget edges compatible gain trueGain ≤ F.card ∧
    (∀ k : ℕ, coverBudget edges compatible gain certified ≤ k ↔
      scoreAt edges compatible gain certified k = certified.card) := by
  have budget (G : Finset E) (hG : G ⊆ edges) (hc : compatible G)
      (hg : covers gain G certified) :
      coverBudget edges compatible gain certified ≤ (G.card : WithTop ℕ) := by
    exact inf_le (f := fun S : Finset E => (S.card : WithTop ℕ))
      (mem_filter.mpr ⟨mem_powerset.mpr hG, hc, hg⟩)
  refine ⟨?_, ?_, ?_⟩
  · refine Finset.le_inf fun G hg => ?_
    obtain ⟨he,hc,ht⟩ := mem_filter.mp hg
    exact budget G (mem_powerset.mp he) hc (hsub.trans ht)
  · exact inf_le (f := fun S : Finset E => (S.card : WithTop ℕ))
      (mem_filter.mpr ⟨mem_powerset.mpr hF, hcompatible, hcovers⟩)
  intro k
  let C := (range (k+1)).biUnion fun j => edges.powersetCard j
  have memC (G : Finset E) : G ∈ C ↔ G ⊆ edges ∧ G.card ≤ k := by
    constructor
    · intro hg
      obtain ⟨j,hj,h⟩ := mem_biUnion.mp hg
      obtain ⟨hs,rfl⟩ := mem_powersetCard.mp h
      exact ⟨hs, Nat.le_of_lt_succ (mem_range.mp hj)⟩
    · rintro ⟨hs,hk⟩
      exact mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le hk),
        mem_powersetCard.mpr ⟨hs,rfl⟩⟩
  let value := fun G : Finset E => if compatible G then (gainUnion gain G ∩ certified).card else 0
  change _ ↔ C.sup value = certified.card
  constructor
  · intro hk
    obtain ⟨G,hg,hsize⟩ := (Finset.inf_le_iff (WithTop.coe_lt_top k)).mp hk
    obtain ⟨he,hc,ht⟩ := mem_filter.mp hg
    apply le_antisymm
    · apply Finset.sup_le
      intro S _
      unfold value
      split
      · exact card_le_card inter_subset_right
      · exact Nat.zero_le _
    · have hG : G ∈ C := (memC G).mpr ⟨mem_powerset.mp he, WithTop.coe_le_coe.mp hsize⟩
      have eq : value G = certified.card := by
        unfold value
        rw [ite_eq_left hc, inter_eq_right.mpr ht]
      exact eq.ge.trans (le_sup hG)
  · intro heq
    have hc : C.Nonempty := ⟨∅, (memC ∅).mpr ⟨empty_subset _, by simp⟩⟩
    obtain ⟨G,hG,hg⟩ := C.exists_mem_eq_sup hc value
    obtain ⟨hs,hk⟩ := (memC G).mp hG
    rw [heq] at hg
    unfold value at hg
    split at hg
    · rename_i h
      have hcov : covers gain G certified :=
        inter_eq_right.mp (eq_of_subset_of_card_le inter_subset_right hg.le)
      exact (budget G hs h hcov).trans (WithTop.coe_le_coe.mpr hk)
    · have hz := card_eq_zero.mp hg
      have hcov : covers gain ∅ certified := by rw [hz]; exact empty_subset _
      exact (budget ∅ (empty_subset _) hempty hcov).trans
        (WithTop.coe_le_coe.mpr (by simp))

theorem packing_lower_bound {E Q : Type*} [DecidableEq E] [DecidableEq Q]
    (edges : Finset E) (compatible : Finset E → Prop) [DecidablePred compatible]
    (gain : E → Finset Q) (certified witness : Finset Q) (hw : witness ⊆ certified)
    (hdisjoint : ∀ q ∈ witness, ∀ r ∈ witness, q ≠ r →
      Disjoint (support edges gain q) (support edges gain r)) :
    (witness.card : WithTop ℕ) ≤ coverBudget edges compatible gain certified := by
  refine Finset.le_inf fun F hF => ?_
  obtain ⟨he,_,hc⟩ := mem_filter.mp hF
  have hs := mem_powerset.mp he
  have select (q : ↥witness) : ∃ e : ↥F, q.val ∈ gain e.val := by
    obtain ⟨e,he,hg⟩ := mem_biUnion.mp (hc (hw q.property))
    exact ⟨⟨e,he⟩,hg⟩
  choose edge hgain using select
  have supp (q : ↥witness) : (edge q).val ∈ support edges gain q.val :=
    mem_filter.mpr ⟨hs (edge q).property, hgain q⟩
  apply WithTop.coe_le_coe.mpr
  apply card_le_card_of_injective (f := edge)
  intro q r eq
  apply Subtype.ext
  by_contra ne
  exact disjoint_left.mp (hdisjoint _ q.property _ r.property ne) (supp q)
    (by rw [eq]; exact supp r)

theorem clade_witness_separation {Taxon E Q : Type*} [DecidableEq Taxon] [DecidableEq Q]
    (edges : Finset E) (gain : E → Finset Q)
    (clade : Q → Finset Taxon) (recipient : E → Finset Taxon)
    (tips : Q → Finset Taxon) (family : Set (Finset Taxon))
    (hlaminar : laminar family)
    (hclade : ∀ q, clade q ∈ family ∧ tips q ⊆ clade q)
    (hrecipient : ∀ e, recipient e ∈ family)
    (hchanged : ∀ e q, q ∈ gain e → ¬ Disjoint (recipient e) (tips q) ∧
      ¬ tips q ⊆ recipient e)
    (q r : Q) (hdisjoint : Disjoint (clade q) (clade r)) :
    Disjoint (support edges gain q) (support edges gain r) := by
  refine disjoint_left.mpr fun e he he' => ?_
  obtain ⟨ht,hn⟩ := hchanged e q (mem_filter.mp he).2
  have hs : recipient e ⊆ clade q := by
    rcases hlaminar _ (hrecipient e) _ (hclade q).1 with hd | h | h
    · exact (ht (hd.mono_right (hclade q).2)).elim
    · exact h
    · exact (hn ((hclade q).2.trans h)).elim
  exact (hchanged e r (mem_filter.mp he').2).1
    (hdisjoint.mono hs (hclade r).2)

end CamusQuartetStop
