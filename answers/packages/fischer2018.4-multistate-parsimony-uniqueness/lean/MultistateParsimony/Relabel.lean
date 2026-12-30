import MultistateParsimony.Small

namespace MultistateParsimony

universe u v w
open Finset

variable {α : Type u} {β : Type v} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β]

/-- Relabelling commutes with deletion of a named taxon. -/
theorem relabel_side_erase (e : α ≃ β) (A : Finset α) (x : α) :
    Equiv.finsetCongr e (A.erase x) =
      (Equiv.finsetCongr e A).erase (e x) := by
  exact Finset.map_erase e.toEmbedding A x

/-- Membership in the labelled deletion deck is invariant under bijective
taxon relabelling. The deleted taxon's identity is transported as well. -/
theorem relabel_deck_member (e : α ≃ β) (S : SplitSystem α)
    (x : α) (A : Finset α) :
    (e x, Equiv.finsetCongr e A) ∈
        deck (Equiv.finsetCongr (Equiv.finsetCongr e) S) ↔
      (x,A) ∈ deck S := by
  rw [mem_deck_iff,mem_deck_iff]
  constructor
  · rintro ⟨B,hB,hBA⟩
    refine ⟨(Equiv.finsetCongr e).symm B,?_,?_⟩
    · simpa only [Equiv.finsetCongr_apply,Finset.mem_map_equiv] using hB
    · apply (Equiv.finsetCongr e).injective
      simpa only [relabel_side_erase,Equiv.apply_symm_apply] using hBA
  · rintro ⟨B,hB,hBA⟩
    refine ⟨Equiv.finsetCongr e B,?_,?_⟩
    · exact Finset.mem_map.mpr ⟨B, hB, rfl⟩
    · rw [← relabel_side_erase,hBA]

/-- The entire deletion deck is carried by the product of the taxon and
side-set equivalences; this is an equality of finite sets, not just counts. -/
theorem relabel_deck (e : α ≃ β) (S : SplitSystem α) :
    deck (Equiv.finsetCongr (Equiv.finsetCongr e) S) =
      (deck S).map (Equiv.prodCongr e (Equiv.finsetCongr e)).toEmbedding := by
  ext w
  rcases w with ⟨y,B⟩
  obtain ⟨x,rfl⟩ := e.surjective y
  obtain ⟨A,rfl⟩ := (Equiv.finsetCongr e).surjective B
  rw [relabel_deck_member]
  change (x,A) ∈ deck S ↔
    (Equiv.prodCongr e (Equiv.finsetCongr e)) (x,A) ∈
      (deck S).map (Equiv.prodCongr e (Equiv.finsetCongr e)).toEmbedding
  exact (Finset.mem_map' _).symm

/-- Missing oriented split counts are unchanged by taxon relabelling. -/
theorem relabel_missing_card (e : α ≃ β) (S U : SplitSystem α) :
    (missing (Equiv.finsetCongr (Equiv.finsetCongr e) S)
      (Equiv.finsetCongr (Equiv.finsetCongr e) U)).card =
        (missing S U).card := by
  simp only [missing,Equiv.finsetCongr_apply,← Finset.map_sdiff,Finset.card_map]

/-- Missing deletion-key counts are unchanged by taxon relabelling. -/
theorem relabel_witness_card (e : α ≃ β) (S U : SplitSystem α) :
    (witnesses (Equiv.finsetCongr (Equiv.finsetCongr e) S)
      (Equiv.finsetCongr (Equiv.finsetCongr e) U)).card =
        (witnesses S U).card := by
  rw [witnesses,relabel_deck,relabel_deck,← Finset.map_sdiff,Finset.card_map]
  rfl

/-- The complete five-taxon certificate applies to any taxon type with a
chosen bijection to `Fin 5`. The representation equalities are explicit. -/
theorem five_witness_certificate_relabel (e : α ≃ Fin 5)
    (S U : SplitSystem α) (P Q : Finset (Finset (Fin 5)))
    (hP : P ∈ fiveCherries) (hQ : Q ∈ fiveCherries)
    (hS : Equiv.finsetCongr (Equiv.finsetCongr e) S = fiveSystem P)
    (hU : Equiv.finsetCongr (Equiv.finsetCongr e) U = fiveSystem Q) :
    2 * (missing S U).card ≤ (witnesses U S).card := by
  have h := five_witness_certificate P hP Q hQ
  rw [← hS,← hU,relabel_missing_card,relabel_witness_card] at h
  exact h

end MultistateParsimony
