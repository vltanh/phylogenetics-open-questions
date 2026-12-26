module

public import TripletDensity.Results

public section

namespace TripletDensityChallenge
open TripletDensity

theorem distinct_blocks_intersection (X : Taxa) (T : Profile) (B C : Taxa)
    (hb : B ∈ blocks X T) (hc : C ∈ blocks X T) (hne : B ≠ C) :
    (B ∩ C).card ≤ 1 :=
  TripletDensity.distinct_blocks_intersection X T B C hb hc hne

theorem observed_unique_block (X : Taxa) (T : Profile) (hw : WellFormed X T)
    (t : Triplet) (ht : t ∈ T) : ∃! B, B ∈ blocks X T ∧ t.1 ⊆ B :=
  TripletDensity.observed_unique_block X T hw t ht

theorem completion_count (X : Taxa) (T : Profile) (hw : WellFormed X T) :
    (completions X T).card = 3^(holes X T).card :=
  TripletDensity.completion_count X T hw

theorem local_completion_of_cell_coverage (k : Nat) (X : Taxa) (T : Profile)
    (hw : WellFormed X T)
    (hcover : ∀ N : Network, N.legal X → N.levelAtMost k → (∀ t ∈ T, N.displays t) →
      ∀ c ∈ holes X T, ∃ x ∈ c, N.displays (c,x)) :
    Feasible k X T ↔ ∃ S ∈ completions X T, Feasible k X S :=
  TripletDensity.local_completion_of_cell_coverage k X T hw hcover

theorem padding_holes (X D : Taxa) (T : Profile) (hw : WellFormed X T)
    (hd : Disjoint X D) : holes (X ∪ D) (pad X D T) = holes X T :=
  TripletDensity.padding_holes X D T hw hd

theorem padding_complete (X D : Taxa) (T : Profile) (hw : WellFormed X T)
    (hd : Disjoint X D) (hn : 3 ≤ X.card) (hne : D.Nonempty) :
    ∀ a ∈ X ∪ D, ∀ b ∈ X ∪ D, a ≠ b → cooccur (pad X D T) a b :=
  TripletDensity.padding_complete X D T hw hd hn hne

theorem padding_exact_new_resolution (X D : Taxa) (T : Profile) (hw : WellFormed X T)
    (hd : Disjoint X D) (c : Taxa) (hU : c ⊆ X ∪ D) (hc : c.card = 3)
    (hD : (c ∩ D).Nonempty) : ∃! d, (c,d) ∈ pad X D T :=
  TripletDensity.padding_exact_new_resolution X D T hw hd c hU hc hD

end TripletDensityChallenge
