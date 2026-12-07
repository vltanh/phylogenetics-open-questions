module

public import Mathlib

@[expose] public section

namespace ScanApprox

abbrev Arcs (n : ℕ) := Finset (Fin n × Fin n)
abbrev Order (n : ℕ) := Equiv.Perm (Fin n)

variable {n : ℕ}

def Topological (E : Arcs n) (σ : Order n) : Prop :=
  ∀ u v, (u, v) ∈ E → σ u < σ v

def Rooted (E : Arcs n) : Prop :=
  ∃ r : Fin n, ∀ v : Fin n, Relation.ReflTransGen (fun u w => (u, w) ∈ E) r v

def WeakStep (E : Arcs n) (S : Finset (Fin n)) (u v : Fin n) : Prop :=
  u ∈ S ∧ v ∈ S ∧ ((u, v) ∈ E ∨ (v, u) ∈ E)

def InComponent (E : Arcs n) (S : Finset (Fin n)) (u v : Fin n) : Prop :=
  u ∈ S ∧ v ∈ S ∧ Relation.ReflTransGen (WeakStep E S) u v

def Connected (E : Arcs n) (S : Finset (Fin n)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, InComponent E S u v

def BlockGraph (E : Arcs n) : Prop :=
  E.Nonempty ∧ Connected E Finset.univ ∧
    ∀ v : Fin n, Connected E (Finset.univ.erase v)

def Boundary (E : Arcs n) (S : Finset (Fin n)) : ℕ :=
  (E.filter fun e => e.1 ∉ S ∧ e.2 ∈ S).card

def MaxOutdegree (E : Arcs n) : ℕ :=
  Finset.univ.sup fun v : Fin n => (E.filter fun e => e.1 = v).card

def OrderCutwidth (E : Arcs n) (σ : Order n) : ℕ :=
  Finset.univ.sup fun atVertex : Fin n =>
    Boundary E (Finset.univ.filter fun u => σ atVertex ≤ σ u)

noncomputable def DirectedCutwidth (E : Arcs n) : ℕ :=
  sInf {w : ℕ | ∃ σ : Order n, Topological E σ ∧ OrderCutwidth E σ = w}

structure TreeExtension (E : Arcs n) where
  root : Fin n
  anc : Fin n → Fin n → Prop
  refl : ∀ v, anc v v
  antisymm : ∀ {u v}, anc u v → anc v u → u = v
  trans : ∀ {u v w}, anc u v → anc v w → anc u w
  fromRoot : ∀ v, anc root v
  comparable : ∀ {u v w}, anc u w → anc v w → anc u v ∨ anc v u
  respectArc : ∀ {u v}, (u, v) ∈ E → anc u v ∧ u ≠ v

noncomputable def Descendants {E : Arcs n} (T : TreeExtension E) (v : Fin n) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter (T.anc v)

def Canonical {E : Arcs n} (T : TreeExtension E) : Prop :=
  ∀ v : Fin n, Connected E (Descendants T v)

noncomputable def TreeWidth {E : Arcs n} (T : TreeExtension E) : ℕ :=
  Finset.univ.sup fun v : Fin n => Boundary E (Descendants T v)

noncomputable def Scanwidth (E : Arcs n) : ℕ :=
  sInf {w : ℕ | ∃ T : TreeExtension E, TreeWidth T = w}

noncomputable def OrderScanwidth (E : Arcs n) (σ : Order n) : ℕ := by
  classical
  exact Finset.univ.sup fun v : Fin n =>
    let suffix := Finset.univ.filter fun u : Fin n => σ v ≤ σ u
    Boundary E (suffix.filter fun u => InComponent E suffix v u)

def StorageApprox (α : ℕ → ℕ) : Prop :=
  ∀ (m : ℕ) (E : Arcs m), (∃ σ : Order m, Topological E σ) →
    ∃ σ : Order m, Topological E σ ∧ OrderCutwidth E σ ≤ α m * DirectedCutwidth E

def LiftFactor (n d : ℕ) : ℕ := 1 + (1 + d) * Nat.log 2 n

end ScanApprox
