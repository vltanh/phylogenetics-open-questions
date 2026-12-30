module
public import TreeNet.Host

@[expose] public section
namespace TreeNet
open Finset
namespace Gene
universe u v
variable {V : Type u} {E : Type v}

@[instance_reducible] noncomputable def mapsFintype [Fintype V] [Fintype E] : (T : Gene V) → Fintype (Maps E T)
  | .leaf _ => inferInstanceAs (Fintype (Location V E))
  | .node _ k kids => by
      letI (i : Fin (k+2)) : Fintype (Maps E (kids i)) := mapsFintype (kids i)
      exact inferInstanceAs (Fintype (Location V E × (∀ i, Maps E (kids i))))

def Lower (N : Network V E) (event : Event) (p q : Location V E) : Prop :=
  match event with
  | .speciation => N.Strict p q
  | .duplication => N.Weak p q

/-- R2.i as printed: child indices may coincide, and different network-child
vertices, rather than different paths to the same target, witness separation. -/
def Branches {I : Type*} (N : Network V E) (event : Event) (p : Location V E)
    (img : I → Location V E) : Prop :=
  match event,p with
  | .speciation,.inl v => ∃ i j a b, N.Outlet v a (img i) ∧ N.Outlet v b (img j) ∧ a ≠ b
  | _,_ => True

/-- Local form of R1–R3. Valid placements at a duplication's child that shares
its parent's arc are themselves duplications; all other adjacent pairs are strict. -/
def Valid (N : Network V E) : (T : Gene V) → Maps E T → Prop
  | .leaf species, p => p = .inl species
  | .node ev _ kids, (p,f) => Allowed ev p ∧
      (∀ i, Valid N (kids i) (f i) ∧ Lower N ev p (root (f i))) ∧
      Branches N ev p (fun i => root (f i))

end Gene
end TreeNet
