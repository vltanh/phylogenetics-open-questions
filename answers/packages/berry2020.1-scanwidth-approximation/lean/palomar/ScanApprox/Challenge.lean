module

public import Mathlib

@[expose] public section

namespace ScanApproxChallenge

abbrev Arcs (n : ℕ) := Finset (Fin n × Fin n)
abbrev Order (n : ℕ) := Equiv.Perm (Fin n)

variable {n : ℕ}

def Topological (E : Arcs n) (σ : Order n) : Prop :=
  ∀ u v, (u, v) ∈ E → σ u < σ v

def Rooted (E : Arcs n) : Prop :=
  ∃ r : Fin n, ∀ v : Fin n, Relation.ReflTransGen (fun u w => (u, w) ∈ E) r v

def InComponent (E : Arcs n) (S : Finset (Fin n)) (u v : Fin n) : Prop :=
  u ∈ S ∧ v ∈ S ∧ Relation.ReflTransGen
    (fun x y => x ∈ S ∧ y ∈ S ∧ ((x, y) ∈ E ∨ (y, x) ∈ E)) u v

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



/-- Lemma 1. The two optimum widths are compared on the same DAG. -/
theorem linearComparison (E : Arcs n) (hn : 0 < n)
    (hconn : Connected E Finset.univ) (hdag : ∃ σ : Order n, Topological E σ) :
    Scanwidth E ≤ DirectedCutwidth E ∧
    DirectedCutwidth E ≤ Scanwidth E +
      (Scanwidth E + MaxOutdegree E) * Nat.log 2 n := by
  sorry

/-- Lemma 2. A single bridge meets the stated convention for a block. -/
theorem blockDegree (E : Arcs n) (hblock : BlockGraph E)
    (hdag : ∃ σ : Order n, Topological E σ) :
    MaxOutdegree E ≤ Scanwidth E ^ 2 := by
  sorry

/-- Theorem 3. Integral form of the two approximation bounds, conditional on the
specified Minimum Storage approximation guarantee. -/
theorem rootedApprox (α : ℕ → ℕ) (hmono : Monotone α) (hstorage : StorageApprox α)
    (E : Arcs n) (hroot : Rooted E) (hdag : ∃ σ : Order n, Topological E σ) :
    ∃ (σ : Order n) (T : TreeExtension E),
      Topological E σ ∧ Canonical T ∧ TreeWidth T = OrderScanwidth E σ ∧
      TreeWidth T ≤ α n * LiftFactor n (Nat.sqrt n + 1) * Scanwidth E ∧
      TreeWidth T ≤ α n * LiftFactor n (MaxOutdegree E) * Scanwidth E := by
  sorry

end ScanApproxChallenge
