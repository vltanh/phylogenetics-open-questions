module

public import RootBlobImage.PortDefs
public import RootBlobImage.ResponseDefs

@[expose] public section
namespace RootBlobImage

def cutGraph {V : Type*} (G : Region V) (S : V → V → Prop) :
    SimpleGraph (Subtype G.inside) where
  Adj x y := x ≠ y ∧ (S x.val y.val ∨ S y.val x.val)
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def traces {V I : Type*} {G : Region V} {u v a b : V}
    (H : TwoPorts G u v a b) (S : I → V → V → Prop)
    (paths : I → List (Sym2 (Subtype G.inside))) : Prop :=
  ∀ i, ∃ p : (cutGraph G (S i)).Walk ⟨u,H.left⟩ ⟨v,H.right⟩,
    p.IsPath ∧ p.edges = paths i

def cutLaw {V I : Type*} [Fintype I] {G : Region V} {u v a b : V}
    (H : TwoPorts G u v a b) (S : I → V → V → Prop) (w : I → ℝ)
    (f : Family) (P : (State → State → ℝ) → ℝ) : Prop :=
  ∃ R : RouteData I (Sym2 (Subtype G.inside)), R.weight = w ∧ traces H S R.path ∧
    ∃ c, legal f c ∧ observable R c = P

end RootBlobImage
