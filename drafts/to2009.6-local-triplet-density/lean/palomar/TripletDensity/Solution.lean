module
public import TripletDensity.Results
public section

namespace TripletDensityChallenge
open TripletDensity

theorem feasible_restrict (k : Nat) (X B : Taxa) (T : Profile)
    (h : Feasible k X T) (hb : B ⊆ X) (hne : B.Nonempty) :
    Feasible k B (restrict T B) :=
  TripletDensity.feasible_restrict k X B T h hb hne

theorem glue (k : Nat) (X Y : Taxa) (T S : Profile) (hx : Feasible k X T)
    (hy : Feasible k Y S) (h : (X ∩ Y).card ≤ 1) :
    Feasible k (X ∪ Y) (T ∪ S) :=
  TripletDensity.glue k X Y T S hx hy h

theorem block_factorization (k : Nat) (X : Taxa) (T : Profile)
    (hne : X.Nonempty) (hw : WellFormed X T) :
    Feasible k X T ↔ ∀ B ∈ blocks X T, Feasible k B (restrict T B) :=
  TripletDensity.block_factorization k X T hne hw

theorem completion_count (X : Taxa) (T : Profile) (hw : WellFormed X T) :
    (completions X T).card = 3^(holes X T).card :=
  TripletDensity.completion_count X T hw

theorem local_completion (k : Nat) (X : Taxa) (T : Profile) (hw : WellFormed X T) :
    Feasible k X T ↔ ∃ S ∈ completions X T, Feasible k X S :=
  TripletDensity.local_completion k X T hw

theorem solve_by_blocks (k : Nat) (X : Taxa) (T : Profile)
    (hne : X.Nonempty) (hw : WellFormed X T) :
    Feasible k X T ↔ ∀ B ∈ blocks X T,
      ∃ S ∈ completions B (restrict T B), Feasible k B S :=
  TripletDensity.solve_by_blocks k X T hne hw

theorem padding_iff (k : Nat) (X D : Taxa) (T : Profile)
    (hne : X.Nonempty) (hw : WellFormed X T) (hd : Disjoint X D) :
    Feasible k (X ∪ D) (pad X D T) ↔ Feasible k X T :=
  TripletDensity.padding_iff k X D T hne hw hd

theorem padding_holes (X D : Taxa) (T : Profile) (hw : WellFormed X T)
    (hd : Disjoint X D) : holes (X ∪ D) (pad X D T) = holes X T :=
  TripletDensity.padding_holes X D T hw hd

theorem padding_complete (X D : Taxa) (T : Profile) (hw : WellFormed X T)
    (hd : Disjoint X D) (hn : 3 ≤ X.card) (hne : D.Nonempty) :
    ∀ a ∈ X ∪ D, ∀ b ∈ X ∪ D, a ≠ b → cooccur (pad X D T) a b :=
  TripletDensity.padding_complete X D T hw hd hn hne

end TripletDensityChallenge
