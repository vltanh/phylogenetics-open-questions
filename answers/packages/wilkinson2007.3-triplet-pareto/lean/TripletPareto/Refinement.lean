module

public import TripletPareto.Hierarchy

set_option autoImplicit false

@[expose] public section

namespace TripletPareto
noncomputable section
open scoped Classical

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem bits_single : ∀ x y, has (singleton x) y = true ↔ x = y := by decide +kernel

theorem bits_union : ∀ A B x, has (union A B) x = true ↔ has A x ∨ has B x := by decide +kernel

theorem bits_disjoint : ∀ A B, (∀ x, has A x → has B x → False) → disjoint A B = true := by
  decide +kernel

theorem bits_full : ∀ A, (∀ x, has A x = true) → A = 63 := by decide +kernel

def Outlines (t : Tree) (xs : List Taxon) :=
  Valid t ∧ ∀ x, has (leaves t) x = true ↔ x ∈ xs

theorem flat_exists (xs : List Taxon) (nd : xs.Nodup) : ∃ t, Outlines t xs := by
  induction xs with
  | nil =>
    refine ⟨.empty,trivial,?_⟩
    exact (by decide +kernel : ∀ x, has (leaves .empty) x = true ↔ x ∈ ([] : List Taxon))
  | cons a xs ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp nd
    obtain ⟨t,v,h⟩ := ih d
    refine ⟨.fork (.leaf a) t,⟨trivial,v,?_⟩,?_⟩
    · apply bits_disjoint
      intro x hx u
      rw [leaves,bits_single] at hx
      exact n (hx.symm ▸ (h _).mp u)
    intro x
    simp only [leaves,bits_union,bits_single,h,List.mem_cons]
    exact or_congr eq_comm Iff.rfl

variable {X : Type} {H : Family X} {a : Taxon → X}

def ProperTrace (H : Family X) (a : Taxon → X) (xs : List Taxon) (C : Cluster X) :=
  H C ∧ (∃ x ∈ xs, C (a x)) ∧ ∃ z ∈ xs, ¬ C (a z)

def Refines (H : Family X) (a : Taxon → X) (xs : List Taxon) (t : Tree) :=
  Outlines t xs ∧ ∀ x ∈ xs, ∀ y ∈ xs, ∀ z ∈ xs, Shows H (a x) (a y) (a z) → Displays t (x,y,z)

theorem trace_pair (l : Laminar H) {xs : List Taxon} {C : Cluster X}
    (p : ProperTrace H a xs C)
    (max : ∀ D, ProperTrace H a xs D → SideSize xs (D ∘ a) ≤ SideSize xs (C ∘ a))
    {x y z : Taxon} (hx : x ∈ xs) (hy : y ∈ xs) (hz : z ∈ xs)
    (h : Shows H (a x) (a y) (a z)) (cx : C (a x)) : C (a y) := by
  obtain ⟨D,d,dx,dy,dz⟩ := h
  rcases l p.1 d (a x) cx dx with e|e
  · have b := max D ⟨d,⟨x,hx,dx⟩,z,hz,dz⟩
    exact side_reverse (C:=C ∘ a) (D:=D ∘ a) (fun u => e (a u)) b hy dy
  exact e _ dy

theorem side_shorter {xs : List Taxon} {f : Cluster Taxon}
    {z} (hz : z ∈ xs) (no : ¬ f z) : (side xs f).length < xs.length := by
  have sub : (side xs f).Sublist xs := List.filter_sublist
  apply Nat.lt_of_le_of_ne sub.length_le
  intro h
  have e := sub.eq_of_length h
  exact no (side_mem.mp (e.symm ▸ hz : z ∈ side xs f)).2

end
end TripletPareto
