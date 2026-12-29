module

public import TripletPareto.Counts
public import TripletPareto.ShapeData

set_option autoImplicit false

@[expose] public section

namespace TripletPareto
noncomputable section
open scoped Classical

variable {X : Type} {A B H : Family X} {q : Site X}

theorem match_flip (m : Matches A B q) : Matches B A q := by
  rcases m with a|b|c
  · exact .inl a.symm
  · exact .inr (.inl b.symm)
  exact .inr (.inr c.symm)

theorem match_self (b : Binary A) (d : Distinct q) : Matches A A q := by
  rcases b.2 _ _ _ d.1 d.2.1 d.2.2 with h|h|h
  · exact .inl ⟨h,h⟩
  · exact .inr (.inl ⟨h,h⟩)
  exact .inr (.inr ⟨h,h⟩)

theorem match_combine (l : Laminar H) (m : Matches A H q) (n : Matches B H q) :
    Matches A B q := by
  rcases m with ⟨a,h⟩|⟨a,h⟩|⟨a,h⟩ <;> rcases n with ⟨b,k⟩|⟨b,k⟩|⟨b,k⟩
  · exact .inl ⟨a,b⟩
  · exact (incompatible l h k).elim
  · exact (incompatible l (flip_show h) k).elim
  · exact (incompatible l h k).elim
  · exact .inr (.inl ⟨a,b⟩)
  · exact (incompatible l (flip_show h) (flip_show k)).elim
  · exact (incompatible l h (flip_show k)).elim
  · exact (incompatible l (flip_show h) (flip_show k)).elim
  exact .inr (.inr ⟨a,b⟩)

theorem coordinate (a : Binary A) (l : Laminar H) (d : Distinct q) :
    credit A B H q ≤ credit A B A q ∧
    (credit A B H q = credit A B A q → Respects A B H q) := by
  have rev : Matches B A q ↔ Matches A B q := ⟨match_flip,match_flip⟩
  by_cases u : Matches A H q <;> by_cases v : Matches B H q <;>
    by_cases w : Matches A B q <;>
    simp [credit,receives,Respects,match_self a d,rev,u,v,w]
  exact w (match_combine l u v)

theorem sum_saturates {Y : Type} (xs : List Y) (f g : Y → Nat)
    (l : ∀ x ∈ xs, f x ≤ g x) (e : (xs.map g).sum ≤ (xs.map f).sum) :
    ∀ x ∈ xs, f x = g x := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ax := l a (by simp)
    have b := fun x (m : x ∈ xs) => l x (by simp [m])
    have s := list_sum_le xs f g b
    simp only [List.map_cons,List.sum_cons] at e
    intro x m
    rcases List.mem_cons.mp m with rfl|m
    · omega
    exact ih b (by omega) x m

/-- `thm:two` A binary input is a maximizer for a pair, and every maximizer respects their agreements and selects a supported resolution. -/
theorem two_inputs (sites : List (Site X)) (d : ∀ q ∈ sites, Distinct q)
    (a : Binary A) (l : Laminar H) :
    pairScore sites A B H ≤ pairScore sites A B A ∧
    (pairScore sites A B A ≤ pairScore sites A B H → ∀ q ∈ sites, Respects A B H q) := by
  have p := fun q (m : q ∈ sites) => (coordinate (B := B) a l (d q m)).1
  exact ⟨list_sum_le _ _ _ p,fun e q m =>
    (coordinate a l (d q m)).2 (sum_saturates sites _ _ p e q m)⟩

end
end TripletPareto
