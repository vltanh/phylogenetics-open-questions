module

public import RootBlobImage.Defs

@[expose] public section
namespace RootBlobImage

/-- A rooted acyclic graph with no leaf in the marked set.
Every vertex except the root is avoided by some root-to-leaf path. -/
structure Region (V : Type*) where
  arc : V → V → Prop
  root : V
  rank : V → ℕ
  earlier : ∀ {x y}, arc x y → rank x < rank y
  first : ∀ x, ¬arc x root
  incoming : ∀ x, x ≠ root → ∃ y, arc y x
  inside : V → Prop
  outgoing : ∀ x, inside x → ∃ y, arc x y
  avoid : ∀ x, x ≠ root → ∃ y, (∀ z, ¬arc y z) ∧
    Relation.ReflTransGen (fun u v => arc u v ∧ v ≠ x) root y

/-- The inside ends are u,v and the outside ends are a,b. -/
structure TwoPorts {V : Type*} (G : Region V) (u v a b : V) : Prop where
  left : G.inside u
  right : G.inside v
  outL : ¬G.inside a
  outR : ¬G.inside b
  crossing : ∀ x y, G.inside x → ¬G.inside y →
    ((G.arc x y ∨ G.arc y x) ↔ (x = u ∧ y = a) ∨ (x = v ∧ y = b))

def soleParent {V : Type*} (G : Region V) (p x : V) : Prop :=
  G.arc p x ∧ ∀ z, G.arc z x → z = p

def oriented {V : Type*} (G : Region V) (u v a b : V) : Prop :=
  (G.inside G.root ∧ G.arc u a ∧ G.arc v b) ∨
  (¬G.inside G.root ∧ soleParent G a u ∧ G.arc v b) ∨
  (¬G.inside G.root ∧ soleParent G b v ∧ G.arc u a)

/-- A switching keeps one incoming arc at each nonroot vertex. -/
structure Chooses {V : Type*} (G : Region V) (S : V → V → Prop) : Prop where
  sub : ∀ {x y}, S x y → G.arc x y
  parent : ∀ x, x ≠ G.root → ∃! y, S y x

def feeds {V : Type*} (G : Region V) (S : V → V → Prop) (x y : V) : Prop :=
  Relation.ReflTransGen (fun p q => G.inside p ∧ S p q ∧ G.inside q) x y

def spans {V : Type*} (G : Region V) (S : V → V → Prop) (z : V) : Prop :=
  G.inside z ∧ (∀ p, G.inside p → ¬ S p z) ∧ ∀ x, G.inside x → feeds G S z x

end RootBlobImage
