module

public import CommonOutgroup.Defs

@[expose] public section
namespace CommonOutgroup

noncomputable section

open Finset

variable {V : Type*}

/-- Rooted triples of a hierarchy in both pair orders. -/
def shown [Fintype V] (H : Hierarchy V) : Finset (Triple V) := by
  classical
  exact univ.filter (OrientedDisplay H)

def listed [Fintype V] (G : SimpleGraph V) : Finset (Triple V) := by
  classical
  exact univ.filter (InputDisplay G)

def splitGraph (M : Finset V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ (x ∈ M ↔ y ∈ M)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def batch [DecidableEq V] (U Z : Finset (Taxon V)) : Finset (Triple V) :=
  (U.offDiag ×ˢ Z).image (fun p => (p.1.1,p.1.2,p.2))

def Link (R : Finset (Triple V)) (S : Finset (Taxon V)) (x y : Taxon V) : Prop :=
  x ∈ S ∧ y ∈ S ∧ ∃ z ∈ S, (x, y, z) ∈ R ∨ (y, x, z) ∈ R

/-- Below each recursive call, proper subclusters join precisely the pairs
in a common connected component of its restricted pair graph. -/
def AhoTree [Fintype V] (R : Finset (Triple V)) (B : Hierarchy V) : Prop :=
  IsTree B ∧ ∀ S ∈ B, ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
    ((∃ C ∈ B, C ⊂ S ∧ x ∈ C ∧ y ∈ C) ↔ Relation.ReflTransGen (Link R S) x y)

def piece (R : Finset (Triple V)) (S : Finset (Taxon V)) (x : Taxon V) :
    Finset (Taxon V) := by
  classical
  exact S.filter (Relation.ReflTransGen (Link R S) x)

def Child (R : Finset (Triple V)) (S T : Finset (Taxon V)) : Prop :=
  ∃ x ∈ S, T = piece R S x

abbrev Call (R : Finset (Triple V)) := Relation.ReflTransGen (Child R)

def runBUILD [Fintype V] (R : Finset (Triple V)) : Hierarchy V := by
  classical
  exact univ.powerset.filter fun S => 2 ≤ S.card ∧ Call R univ S

/-- Child containing a given leaf in the restriction to S. -/
def relatives (H : Hierarchy V) (S : Finset (Taxon V)) (x : Taxon V) :
    Finset (Taxon V) := by
  classical
  exact S.filter fun y => x = y ∨ ∃ U ∈ H, x ∈ U ∧ y ∈ U ∧ ¬ S ⊆ U

def localWeight (s p : ℕ) : ℕ := (p - 1) * (s - p)

def baseWeight (n : ℕ) : ℕ := (n - 1) * (n - 2)
def surplus (n : ℕ) : ℕ := (n / 2) * ((n - 1) / 2) * (n - 5)

def assigned [DecidableEq V] (H : Hierarchy V) (S : Finset (Taxon V)) (x : Taxon V) :
    Finset (Triple V) :=
  let K := relatives H S x
  {x} ×ˢ (K.erase x ×ˢ (S \ K))

def atNode [DecidableEq V] (H : Hierarchy V) (S : Finset (Taxon V)) :
    Finset (Triple V) :=
  S.biUnion (assigned H S)

def Proper (R : Finset (Triple V)) : Prop :=
  ∀ t ∈ R, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2

/-- Source vertex 'none', distinct terminal and undirected labelled edges. -/
structure Graph (V C : Type*) where
  terminal : V
  edge : C → Option V → Option V → Prop
  flip : ∀ {j x y}, edge j x y → edge j y x
  ne : ∀ {j x y}, edge j x y → x ≠ y

variable {C : Type*} {a r : ℕ}

def Separates (G : Graph V C) (S : Finset (Option V)) : Prop :=
  none ∈ S ∧ some G.terminal ∉ S

def colors [Fintype C] (G : Graph V C) (S : Finset (Option V)) : Finset C := by
  classical
  exact univ.filter fun j => ∃ x ∈ S, ∃ y ∉ S, G.edge j x y

def cost [Fintype C] (G : Graph V C) (S : Finset (Option V)) : ℕ :=
  (colors G S).card

abbrev Parts (V C : Type*) (a r : ℕ) := Fin a ⊕ V ⊕ C × Fin r
abbrev Leaf (V C : Type*) (a r : ℕ) := Taxon (Parts V C a r)
abbrev Tree (V C : Type*) (a r : ℕ) := Hierarchy (Parts V C a r)

def node : Option V → Leaf V C a r := Option.map (Sum.inr ∘ Sum.inl)
def anchor (x : Fin a) : Leaf V C a r := some (.inl x)
def marker (j : C) (i : Fin r) : Leaf V C a r := some (.inr (.inr (j, i)))

variable [Fintype V] [Fintype C]

/-- Required triples in both pair orders. -/
def demands (G : Graph V C) (a r : ℕ) : Finset (Triple (Parts V C a r)) := by
  classical
  exact univ.filter fun t =>
    (∃ x, t = (none, anchor x, node (some G.terminal)) ∨
      t = (anchor x, none, node (some G.terminal))) ∨
    (∃ j u v i, G.edge j u v ∧ t = (node u, node v, marker j i))

def extract (G : Graph V C) (H : Tree V C a r) : Finset (Option V) := by
  classical
  exact univ.filter fun x => Displays H none (node x) (node (some G.terminal))

def block (S : Finset (Option V)) : Finset (Leaf V C a r) := by
  classical
  exact S.image node

def anchors (V C : Type*) (a r : ℕ) : Finset (Leaf V C a r) := by
  classical
  exact univ.image anchor

def marks (V : Type*) (a r : ℕ) (J : Finset C) : Finset (Leaf V C a r) := by
  classical
  exact (J ×ˢ univ).image (fun p => marker p.1 p.2)

def core (G : Graph V C) (S : Finset (Option V)) (a r : ℕ) :
    Finset (Leaf V C a r) := by
  classical
  exact anchors V C a r ∪ marks V a r (univ \ colors G S) ∪ block S

def realize (G : Graph V C) (S : Finset (Option V)) (a r : ℕ) : Tree V C a r := by
  classical
  let K := core G S a r
  let Q : Finset (Leaf V C a r) := block (univ \ S)
  exact ({univ, K ∪ Q, K, block S, Q} : Tree V C a r).filter (fun Y => 2 ≤ Y.card)

def ordinary (V C : Type*) [Fintype V] [Fintype C] (r : ℕ) : ℕ :=
  Fintype.card V + 1 + Fintype.card C * r

def scale (a r : ℕ) : ℕ := a * (a - 1) * r

def Excludes (P : Finset (Triple (Parts V C a r))) : Prop :=
  ∀ (j : C) (i : Fin r) (b d : Fin a), (anchor b, anchor d, marker j i) ∉ P

def forced (R : Finset (Triple V)) : Finset (Triple V) := by
  classical
  exact univ.filter fun t => ∀ H, IsTree H → R ⊆ shown H → t ∈ shown H

def Disconnects (G : Graph V C) (D : Finset C) : Prop :=
  ¬ Relation.ReflTransGen (fun u v => ∃ j ∉ D, G.edge j u v) none (some G.terminal)

def mandatory (G : Graph V C) : Finset C := by
  classical
  exact univ.filter fun j => ∀ S, Separates G S → j ∈ colors G S

def residual (G : Graph V C) : Graph V C where
  terminal := G.terminal
  edge j x y := j ∉ mandatory G ∧ G.edge j x y
  flip := fun he => ⟨he.1,G.flip he.2⟩
  ne := fun he => G.ne he.2

def Avoidable (G : Graph V C) : Prop :=
  ∀ j, ∃ S, Separates G S ∧ j ∉ colors G S

def probes [DecidableEq V] (R : Finset (Triple V)) : Finset (Hierarchy V) := by
  classical
  let tests := univ.filter fun t =>
    IsTree (runBUILD (insert t R)) ∧ insert t R ⊆ shown (runBUILD (insert t R))
  exact insert (runBUILD R) (tests.image (fun t => runBUILD (insert t R)))

def shared (F : Finset (Hierarchy V)) : Finset (Triple V) := by
  classical
  exact univ.filter fun t => ∀ K ∈ F, t ∈ shown K

end

end CommonOutgroup
