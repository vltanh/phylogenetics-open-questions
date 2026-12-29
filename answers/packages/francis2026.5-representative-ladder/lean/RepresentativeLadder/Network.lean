module

public import RepresentativeLadder.Defs

@[expose] public section

namespace RepresentativeLadder

structure Network (V X : Type) where
  root : V
  arc : V → V → Prop
  leaf : X → V
  rank : V → ℕ

def single {V : Type} (p : V → Prop) : Prop := ∃ x, ∀ y, p y ↔ y = x

def double {V : Type} (p : V → Prop) : Prop :=
  ∃ x y, x ≠ y ∧ ∀ z, p z ↔ z = x ∨ z = y

abbrev below {V : Type} (e : V → V → Prop) := Relation.ReflTransGen e

variable {V X : Type}

/-- The parents of a common child are incomparable exactly when incoming
arcs admit no shortcut. A labelled leaf is precisely a sink. -/
structure Normal (G : Network V X) : Prop where
  increasing : ∀ x y, G.arc x y → G.rank x < G.rank y
  source : ∀ x, ¬ G.arc x G.root
  split : double (G.arc G.root)
  labels : Function.Injective G.leaf
  sinks : ∀ v, (∀ w, ¬ G.arc v w) ↔ ∃ a, G.leaf a = v
  degrees : ∀ v, v ≠ G.root →
    (single (fun u => G.arc u v) ∧ ((∀ w, ¬ G.arc v w) ∨ double (G.arc v))) ∨
    (double (fun u => G.arc u v) ∧ single (G.arc v))
  treeChild : ∀ v w, G.arc v w → ∃ t, ∀ p, G.arc p t ↔ p = v
  incomparable : ∀ x y z, G.arc x z → G.arc y z → x ≠ y → ¬ below G.arc x y

def Switching (G : Network V X) (e : V → V → Prop) : Prop :=
  (∀ x y, e x y → G.arc x y) ∧ ∀ x, x ≠ G.root → single (fun u => e u x)

def shows (G : Network V X) (a b c : X) : Prop :=
  ∃ e, Switching G e ∧ ∃ v, below e v (G.leaf a) ∧ below e v (G.leaf b) ∧
    ¬ below e v (G.leaf c)

def samePair (u v a b : X) : Prop := (a = u ∧ b = v) ∨ (a = v ∧ b = u)

inductive Fork (n : ℕ)
  | root
  | arm (side : Bool) (i : Fin (n+1))
  | join (i : Fin n)
  | tip (i : Fin n)
  deriving Fintype, DecidableEq

variable {n : ℕ}

abbrev Taxa (n : ℕ) := Bool ⊕ Fin n

def arcs (n : ℕ) : Fork n → Fork n → Prop
  | .root, .arm _ i => i = 0
  | .arm b i, .arm c j => b = c ∧ i.val+1 = j.val
  | .arm _ i, .join j => i.val = j.val
  | .join i, .tip j => i = j
  | _, _ => False

def heightOf (n : ℕ) : Fork n → ℕ
  | .root => 0
  | .arm _ i => i.val+1
  | .join _ => n+2
  | .tip _ => n+3

def taxon : Taxa n → Fork n
  | .inl b => .arm b (Fin.last n)
  | .inr i => .tip i

def fan (lab : X ≃ Taxa n) : Network (Fork n) X :=
  ⟨.root, arcs n, taxon ∘ lab, heightOf n⟩

def switched (f : Fin n → Bool) (x y : Fork n) : Prop :=
  arcs n x y ∧ (∀ b i j, x = .arm b i → y = .join j → f j = b)

def zone (f : Fin n → Bool) (b : Bool) : Fork n → Prop
  | .root => False
  | .arm c _ => b = c
  | .join i | .tip i => b = f i

def bank (f : Fin n → Bool) : Taxa n → Bool := Sum.elim id f

noncomputable def netScore (G : Network V (Fin n)) (rows : List (WeightedTriple n)) : ℕ := by
  classical
  exact (rows.map fun t => if shows G t.a t.b t.c then t.weight else 0).sum

noncomputable def lost (u v : Fin n) (rows : List (WeightedTriple n)) : ℕ := by
  classical
  exact (rows.map fun t => if samePair u v t.a t.b then t.weight else 0).sum

end RepresentativeLadder
