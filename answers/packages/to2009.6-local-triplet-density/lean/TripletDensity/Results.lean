module
public import TripletDensity.Defs
public section

namespace TripletDensity

theorem feasible_restrict (k : Nat) (X B : Taxa) (T : Profile)
    (h : Feasible k X T) (hb : B ⊆ X) (hne : B.Nonempty) :
    Feasible k B (restrict T B) := by
  sorry

theorem glue (k : Nat) (X Y : Taxa) (T S : Profile) (hx : Feasible k X T)
    (hy : Feasible k Y S) (h : (X ∩ Y).card ≤ 1) :
    Feasible k (X ∪ Y) (T ∪ S) := by
  sorry

theorem block_factorization (k : Nat) (X : Taxa) (T : Profile)
    (hne : X.Nonempty) (hw : WellFormed X T) :
    Feasible k X T ↔ ∀ B ∈ blocks X T, Feasible k B (restrict T B) := by
  sorry

theorem completion_count (X : Taxa) (T : Profile) (hw : WellFormed X T) :
    (completions X T).card = 3^(holes X T).card := by
  sorry

theorem local_completion (k : Nat) (X : Taxa) (T : Profile) (hw : WellFormed X T) :
    Feasible k X T ↔ ∃ S ∈ completions X T, Feasible k X S := by
  sorry

theorem solve_by_blocks (k : Nat) (X : Taxa) (T : Profile)
    (hne : X.Nonempty) (hw : WellFormed X T) :
    Feasible k X T ↔ ∀ B ∈ blocks X T,
      ∃ S ∈ completions B (restrict T B), Feasible k B S := by
  sorry

theorem padding_iff (k : Nat) (X D : Taxa) (T : Profile)
    (hne : X.Nonempty) (hw : WellFormed X T) (hd : Disjoint X D) :
    Feasible k (X ∪ D) (pad X D T) ↔ Feasible k X T := by
  sorry

theorem padding_holes (X D : Taxa) (T : Profile) (hw : WellFormed X T)
    (hd : Disjoint X D) : holes (X ∪ D) (pad X D T) = holes X T := by
  sorry

theorem padding_complete (X D : Taxa) (T : Profile) (hw : WellFormed X T)
    (hd : Disjoint X D) (hn : 3 ≤ X.card) (hne : D.Nonempty) :
    ∀ a ∈ X ∪ D, ∀ b ∈ X ∪ D, a ≠ b → cooccur (pad X D T) a b := by
  sorry

end TripletDensity
