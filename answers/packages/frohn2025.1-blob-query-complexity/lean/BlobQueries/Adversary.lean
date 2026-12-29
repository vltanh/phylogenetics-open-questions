module

public import BlobQueries.AdversaryDefs
public import BlobQueries.Oracle

@[expose] public section

noncomputable section

namespace BlobQueries.Network.Hard

open Finset

variable {n : ℕ}


open Vertex

variable {a b i j : Fin n} {t : Bool} {u v w : Vertex n}

theorem rises (e : arc a b u v) : number u < number v := by
  cases u <;> cases v <;> simp [arc, number] at *
  omega

theorem incoming (a b : Fin n) (v : Vertex n) (h : v ≠ root) : ∃ u, arc a b u v := by
  cases v with
  | root => exact (h rfl).elim
  | rail t i =>
    by_cases hi : i.val = 0
    · exact ⟨root, hi⟩
    exact ⟨rail t ⟨i.val - 1, by omega⟩, rfl, by simp; omega⟩
  | hybrid i => exact ⟨rail false i, rfl⟩
  | fork i => exact ⟨hybrid i, rfl⟩
  | tip i => exact ⟨fork (group a b i), rfl⟩

theorem predecessor (e : arc a b u v) (e' : arc a b w v)
    (h : ∀ i, v ≠ hybrid i) : u = w := by
  cases v with
  | hybrid i => exact (h i rfl).elim
  | _ =>
    cases u <;> cases w <;> simp [arc, Fin.ext_iff] at *
    all_goals grind

def slot (b : Fin n) : Vertex n → Vertex n → Bool
  | root, rail t _ => t
  | rail _ _, rail _ _ => true
  | fork _, tip x => decide (x = b)
  | _, _ => false

theorem slot_injective (e : arc a b u v) (e' : arc a b u w)
    (h : slot b u v = slot b u w) : v = w := by
  cases u <;> cases v <;> cases w <;> simp [arc, slot] at *
  all_goals unfold group at *; grind

def model (a b : Fin n) : Model (Fin n) (Vertex n) where
  edge := arc a b
  rank := number
  rises := rises
  root := root
  taxon := tip
  injective := fun _ _ h => Vertex.tip.inj h
  source p := by cases p <;> simp [arc]
  incoming := incoming a b
  terminal i v := by cases v <;> simp [arc]
  pendant i := by
    refine ⟨fork (group a b i), rfl, ?_⟩
    intro v h
    cases v <;> simp_all [arc]
  binary {u v w x} e e' ne ex := by
    have hne : slot b u v ≠ slot b u w := fun h => ne (slot_injective e e' h)
    have hor : slot b u x = slot b u v ∨ slot b u x = slot b u w := by
      cases hv : slot b u v <;> cases hw : slot b u w <;> cases hx : slot b u x <;> simp_all
    exact hor.imp (slot_injective ex e) (slot_injective ex e')
  tree_node {u v w x y} e e' ne ex ey := by
    apply predecessor ex ey
    intro i hi
    subst u
    cases v <;> cases w <;> simp_all [arc]

end BlobQueries.Network.Hard
