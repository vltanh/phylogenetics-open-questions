module

public import QuotaConsensus.Coalition

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace QuotaConsensus

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]


variable {β : Type*} [Fintype β] [DecidableEq β]

theorem vote_extension (e : α ↪ β) (P : Profile α ι) (hp : Ballots P) (a : SP α) :
    votes (fun i => extendBallot e (P i)) (liftPair e a) = votes P a := by
  ext i
  rw [mem_votes, mem_votes, lift_mem e (hp i)]

theorem stable_extension (e : α ↪ β) (W : Families ι) (hw : Admissible W)
    (P : Profile α ι) (hp : Ballots P) :
    elect W (fun i => extendBallot e (P i)) = extendBallot e (elect W P) := by
  let Q := fun i => extendBallot e (P i)
  have hq : Ballots Q := fun i => extend_compatible _ (hp i)
  have ok : Compatible (elect W Q) := (sufficient (elect_represents _) hw).safe _ hq
  have eq (a : SP α) : liftPair e a ∈ elect W Q ↔ a ∈ elect W P := by
    rw [elect_represents _ _ hq, elect_represents _ _ hp, lift_kind, show votes Q (liftPair e a) =
      votes P a from vote_extension _ P hp a]
    simp only [Valid, liftPair, map_nonempty, disjoint_map]
  ext a
  rw [extend_mem]
  constructor
  · intro ha
    have hA := ((elect_represents _ Q hq a).mp ha).2
    obtain ⟨i, hi, _⟩ := hw.meet hA hA
    rcases (extend_mem e).mp ((mem_votes Q a i).mp hi) with hr | ht | ⟨b, _, rfl⟩
    · exact Or.inl hr
    · exact Or.inr (Or.inl ht)
    · exact Or.inr (Or.inr ⟨b, (eq b).mp ha, rfl⟩)
  · rintro (rfl | ⟨x, rfl⟩ | ⟨b, hb, rfl⟩)
    · exact ok.root
    · exact ok.tips x
    · exact (eq b).mpr hb

end QuotaConsensus
