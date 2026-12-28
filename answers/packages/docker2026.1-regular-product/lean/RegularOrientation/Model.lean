import Mathlib

namespace RegularOrientation

abbrev Arc (V : Type*) := V → V → Prop

def simpleUndirected {V : Type*} (G : Arc V) : Prop :=
  (∀ ⦃x y⦄, G x y → G y x) ∧ ∀ x, ¬ G x x

def orientation {V : Type*} (G D : Arc V) : Prop :=
  (∀ u v, G u v ↔ D u v ∨ D v u) ∧ ∀ u v, D u v → ¬ D v u

def acyclic {V : Type*} (D : Arc V) : Prop :=
  ∀ v, ¬ Relation.TransGen D v v

def nontransitive {V : Type*} (D : Arc V) : Prop :=
  ∀ u v, D u v → ¬ Relation.TransGen (fun x y => D x y ∧ (x, y) ≠ (u, v)) u v

def source {V : Type*} (D : Arc V) (s : V) : Prop :=
  ∀ v, ¬ D v s

def sink {V : Type*} (D : Arc V) (t : V) : Prop :=
  ∀ v, ¬ D t v

def uniqueSource {V : Type*} (D : Arc V) (s : V) : Prop :=
  source D s ∧ ∀ v, source D v → v = s

def uniqueSink {V : Type*} (D : Arc V) (t : V) : Prop :=
  sink D t ∧ ∀ v, sink D v → v = t

def ntSt {V : Type*} (G D : Arc V) (s t : V) : Prop :=
  orientation G D ∧ acyclic D ∧ nontransitive D ∧ uniqueSource D s ∧ uniqueSink D t

def cartesian {V W : Type*} (G : Arc V) (H : Arc W) : Arc (V × W) :=
  fun p q => (p.2 = q.2 ∧ G p.1 q.1) ∨ (p.1 = q.1 ∧ H p.2 q.2)

def horizontal {V W : Type*} (D : Arc (V × W)) (h : W) : Arc V :=
  fun x y => D (x, h) (y, h)

def vertical {V W : Type*} (D : Arc (V × W)) (g : V) : Arc W :=
  fun x y => D (g, x) (g, y)

noncomputable def degree {V : Type*} (G : Arc V) (v : V) : ℕ :=
  Nat.card {w // G v w}

abbrev CrownVertex (r : ℕ) := Fin (r+1) × Bool

def crown {r : ℕ} : Arc (CrownVertex r) :=
  fun p q => p.2 ≠ q.2 ∧ p.1 ≠ q.1

def crownRank {r : ℕ} (p : CrownVertex r) : ℕ :=
  if p.2 then (if p.1 = 0 then 3 else 1)
  else (if p.1 = 0 then 0 else 2)

def orientedCrown {r : ℕ} : Arc (CrownVertex r) :=
  fun p q => crown p q ∧ crownRank p < crownRank q

def edgeFactor : Arc Bool := (· ≠ ·)

def edgeOrientation : Arc Bool := fun a b => a = false ∧ b = true

end RegularOrientation
