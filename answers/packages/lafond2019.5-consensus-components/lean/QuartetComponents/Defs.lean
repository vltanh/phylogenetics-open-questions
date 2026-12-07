module
public import Mathlib

@[expose] public section
open scoped Classical BigOperators
namespace QuartetComponents

/-- An edge-rooted presentation. Internal branching is binary. -/
inductive Shape (n : ℕ) where
  | leaf (x : Fin n)
  | fork (left right : Shape n)

def Shape.labels {n : ℕ} : Shape n → List (Fin n)
  | .leaf x => [x]
  | .fork l r => l.labels ++ r.labels

/-- Every child edge cuts off a rooted subtree, including either root child. -/
def Shape.clusters {n : ℕ} : Shape n → List (List (Fin n))
  | .leaf x => [[x]]
  | .fork l r => (l.labels ++ r.labels) :: (l.clusters ++ r.clusters)

def Shape.complete {n : ℕ} (t : Shape n) : Prop :=
  t.labels.Nodup ∧ ∀ x : Fin n, x ∈ t.labels

def separates {n : ℕ} (t : Shape n) (a b c d : Fin n) : Prop :=
  ∃ s ∈ t.clusters,
    (a ∈ s ∧ b ∈ s ∧ c ∉ s ∧ d ∉ s) ∨
    (c ∈ s ∧ d ∈ s ∧ a ∉ s ∧ b ∉ s)

/-- The increasing enumeration of four distinct taxa, counted once. -/
abbrev Quad (n : ℕ) := {xs : Fin 4 → Fin n // StrictMono xs}

noncomputable instance quadFintype (n : ℕ) : Fintype (Quad n) := Fintype.ofFinite _

def displays {n : ℕ} (t : Shape n) (Q : Quad n) (j : Fin 3) : Prop :=
  let x := Q.val
  if j = 0 then separates t (x 0) (x 1) (x 2) (x 3)
  else if j = 1 then separates t (x 0) (x 2) (x 1) (x 3)
  else separates t (x 0) (x 3) (x 1) (x 2)

/-- Quartet codes are identified only when all their displayed resolutions agree.
A witness is a complete tree having exactly this code. -/
abbrev Topology (n : ℕ) :=
  { r : Quad n → Fin 3 // ∃ t : Shape n, t.complete ∧
    ∀ Q j, displays t Q j ↔ r Q = j }

abbrev Profile (n : ℕ) := Multiset (Topology n)

noncomputable def frequency {n : ℕ} (P : Profile n) (Q : Quad n) (j : Fin 3) : ℕ :=
  (P.filter (fun t => t.val Q = j)).card

noncomputable def score {n : ℕ} (P : Profile n) (t : Topology n) : ℕ :=
  ∑ Q : Quad n, frequency P Q (t.val Q)

/-- Pairs for resolutions 0 = ab|cd, 1 = ac|bd, 2 = ad|bc. -/
def paired {n : ℕ} (Q : Quad n) (j : Fin 3) : Fin n × Fin n × Fin n × Fin n :=
  let x := Q.val
  if j = 0 then (x 0,x 1,x 2,x 3)
  else if j = 1 then (x 0,x 2,x 1,x 3)
  else (x 0,x 3,x 1,x 2)

def groups {n : ℕ} (S : Finset (Fin n)) (Q : Quad n) (j : Fin 3) : Prop :=
  let (a,b,c,d) := paired Q j
  (a ∈ S ∧ b ∈ S ∧ c ∉ S ∧ d ∉ S) ∨ (c ∈ S ∧ d ∈ S ∧ a ∉ S ∧ b ∉ S)

def hasSplit {n : ℕ} (t : Topology n) (S : Finset (Fin n)) : Prop :=
  ∀ Q j, groups S Q j → t.val Q = j

def shared {n : ℕ} (P : Profile n) (S : Finset (Fin n)) : Prop :=
  ∀ t ∈ P, hasSplit t S

def eligible {n : ℕ} (P : Profile n) (t : Topology n) : Prop :=
  ∀ S, shared P S → hasSplit t S

noncomputable def missed {n : ℕ} (t : Topology n) (S : Finset (Fin n)) : ℕ :=
  (Finset.univ.filter (fun Q : Quad n => ∃ j, groups S Q j ∧ t.val Q ≠ j)).card

def optimal {n : ℕ} (P : Profile n) (t : Topology n) : Prop :=
  ∀ u, score P u ≤ score P t

def clade {n : ℕ} (P : Profile n) (o : Fin n) (S : Finset (Fin n)) : Prop :=
  o ∉ S ∧ S.Nonempty ∧ shared P S

noncomputable def vertices {n : ℕ} (P : Profile n) (o : Fin n) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun S => clade P o S ∧ 2 ≤ S.card

def incident {n : ℕ} (P : Profile n) (o : Fin n) (S Y : Finset (Fin n)) : Prop :=
  Y = Sᶜ ∨ (clade P o Y ∧ Y ⊂ S ∧
    ¬ ∃ Z, clade P o Z ∧ Y ⊂ Z ∧ Z ⊂ S)

def centered {n : ℕ} (P : Profile n) (o : Fin n) (S : Finset (Fin n)) (Q : Quad n) : Prop :=
  ∀ Y, incident P o S Y → ∀ i j : Fin 4, i ≠ j → ¬ (Q.val i ∈ Y ∧ Q.val j ∈ Y)

noncomputable def fixedCount {n : ℕ} (P : Profile n) (o : Fin n) : ℕ :=
  (Finset.univ.filter fun Q : Quad n => ∀ S ∈ vertices P o, ¬ centered P o S Q).card

noncomputable def localScore {n : ℕ} (P : Profile n) (o : Fin n) (S : Finset (Fin n))
    (t : Topology n) : ℕ :=
  ∑ Q : Quad n, if centered P o S Q then frequency P Q (t.val Q) else 0

def bestHere {n : ℕ} (P : Profile n) (o : Fin n) (S : Finset (Fin n)) (t : Topology n) : Prop :=
  ∀ u, eligible P u → localScore P o S u ≤ localScore P o S t

/-- A local code identifies refinements when they agree on all four-port resolutions.
A vertex of degree three has a single empty code. -/
def bestCodes {n : ℕ} (P : Profile n) (o : Fin n) (S : Finset (Fin n)) :
    Set ({Q : Quad n // centered P o S Q} → Fin 3) :=
  {r | ∃ t : Topology n, eligible P t ∧ bestHere P o S t ∧ ∀ Q, r Q = t.val Q.val}

abbrev Weights (d : ℕ) := Quad d → Fin 3 → ℕ

def supports {n : ℕ} (L R : Finset (Fin n)) (Q : Quad n) (j : Fin 3) : Prop :=
  let colour := fun (x : Fin n) => if x ∈ L then (0 : ℕ) else if x ∈ R then 1 else 2
  let (a,b,c,d) := paired Q j
  colour a ≠ colour c ∧ colour a ≠ colour d ∧ colour b ≠ colour c ∧ colour b ≠ colour d ∧
    ((colour a = colour b ∧ colour c ≠ colour d) ∨ (colour c = colour d ∧ colour a ≠ colour b))

noncomputable def tripWeight {n : ℕ} (w : Weights n) (L R : Finset (Fin n)) : ℕ :=
  ∑ Q : Quad n, ∑ j : Fin 3, if supports L R Q j then w Q j else 0

noncomputable def accumulate {n : ℕ} (w : Weights n) : Shape n → ℕ
  | .leaf _ => 0
  | .fork a b => accumulate w a + accumulate w b + tripWeight w a.labels.toFinset b.labels.toFinset

/-- Scores attained by binary subtrees with exactly the specified leaf set. -/
def scoreSet {n : ℕ} (w : Weights n) (U : Finset (Fin n)) : Set ℕ :=
  {z | ∃ t : Shape n, t.labels.Nodup ∧ t.labels.toFinset = U ∧ z = accumulate w t}

noncomputable def state {n : ℕ} (w : Weights n) (U : Finset (Fin n)) : ℕ := sSup (scoreSet w U)

/-- Multiplicity of the quartet at tripartitions of an edge-rooted tree. -/
noncomputable def tripCount {n : ℕ} (Q : Quad n) (j : Fin 3) : Shape n → ℕ
  | .leaf _ => 0
  | .fork a b => tripCount Q j a + tripCount Q j b +
      (if supports a.labels.toFinset b.labels.toFinset Q j then 1 else 0)

/-- The independent score and maximizers for a family of local choices. -/
def additiveScore {ι : Type*} [Fintype ι] {α : ι → Type*}
    (localScore : ∀ i, α i → ℕ) (x : ∀ i, α i) : ℕ := ∑ i, localScore i (x i)

def globalBest {ι : Type*} [Fintype ι] {α : ι → Type*}
    (localScore : ∀ i, α i → ℕ) (x : ∀ i, α i) : Prop :=
  ∀ y, additiveScore localScore y ≤ additiveScore localScore x

def localBest {α : Type*} (f : α → ℕ) (x : α) : Prop := ∀ y, f y ≤ f x

end QuartetComponents
