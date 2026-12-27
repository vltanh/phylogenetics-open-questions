module

public import SparseMasn.Descriptors

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace SparseMasn

variable {n v w : ℕ} {N : Network n v}


variable {M : Network n w} {G : Grammar n v} {H : Grammar n w}
    {u a b : State v} {z c d : State w} {T U : Tree n} {i : Fin n}


variable {B : Finset (Fin v)} {C : Finset (Fin w)} {x y : State v}
    {r q : State w} {D : ℕ}


variable {s : State v → State w → ℕ} {X Y : Tree n}
    {a' b' : State w}


variable {A : Sides v w} {R : Sides w v}

theorem side_table (vn : N.Valid) (ng : G.Represents N) (C : Finset (Fin w))
    (s : State v → State w → ℕ) (A : Sides v w) :
    Maintained G B C s A ↔
      ∀ u x z, z.1 ∈ C → A u x z = weight G B u x (fun a => s a z) := by
  constructor
  · intro p u
    induction u using WellFounded.induction
        (measure (fun u : State v => #(N.descendants u.1))).wf with
    | h u ih =>
      intro x z k
      rw [p _ _ _ k]
      split
      · rw [weight_rec]
        split
        · rfl
        · apply congrArg (max _)
          apply Finset.sup_congr rfl
          intro a ha
          exact ih a (Network.down vn (ng.2.2.2.1 _ _ (List.mem_toFinset.mp ha))) x z k
      · exact (weight_zero ng.closed (by assumption) _).symm
  · intro p u x z k
    rw [p _ _ _ k]
    split
    · rw [weight_rec]
      split
      · rfl
      · apply congrArg (max _)
        exact Finset.sup_congr rfl (fun a _ => (p a x z k).symm)
    · exact weight_zero ng.closed (by assumption) _

theorem query_eq (vn : N.Valid) (vm : M.Valid) (ng : G.Represents N) (mh : H.Represents M)
    (left : Maintained G B C s A) (right : Maintained H C B (fun z u => s u z) R) :
    query G B H C s A R = resolve G B H C s := by
  funext u z
  unfold query resolve shortcut
  split
  · rfl
  · apply congrArg (max _)
    apply congrArg (max _)
    apply Finset.sup_congr rfl
    intro k hk
    obtain ⟨x,y⟩ := mem_product.mp hk
    exact congrArg₂ Nat.add ((side_table vn ng C s A).mp left _ _ _ (mem_filter.mp y).2.2)
      ((side_table vm mh B _ R).mp right _ _ _ (mem_filter.mp x).2.2)

theorem fill_tables (vn : N.Valid) (vm : M.Valid) (ng : G.Represents N) (mh : H.Represents M) :
    (∃ A R, Filled G B H C s A R) ↔ Consistent G B H C s := by
  constructor
  · rintro ⟨A,R,f,g,t⟩
    rw [query_eq vn vm ng mh f g] at t
    exact t
  · intro ok
    let A := fun u x z => weight G B u x (fun a => s a z)
    let R := fun z r u => weight H C z r (fun b => s u b)
    have f : Maintained G B C s A := (side_table vn ng _ _ _).mpr (fun _ _ _ _ => rfl)
    have g : Maintained H C B (fun z u => s u z) R :=
      (side_table vm mh _ _ _).mpr (fun _ _ _ _ => rfl)
    exact ⟨A,R,f,g,by rw [query_eq vn vm ng mh f g]; exact ok⟩

end SparseMasn
