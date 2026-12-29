module

public import Std
public import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TripletStar

abbrev Taxon := Fin 6
abbrev Triple := Taxon × Taxon × Taxon
abbrev Mask := Fin 64

def union (A B : Mask) : Mask := ⟨(A.val ||| B.val) % 64, Nat.mod_lt _ (by decide)⟩
def singleton (a : Taxon) : Mask := ⟨2 ^ a.val % 64, Nat.mod_lt _ (by decide)⟩
def has (A : Mask) (a : Taxon) : Bool := ((A.val >>> a.val) &&& 1) == 1
def disjoint (A B : Mask) : Bool := (A.val &&& B.val) == 0

/-- Rooted binary trees. Empty branches are allowed and carry no relationships. -/
inductive Tree where
  | empty : Tree
  | leaf : Taxon → Tree
  | fork : Tree → Tree → Tree
  deriving DecidableEq, Repr

@[simp] def leaves : Tree → Mask
  | .empty => 0
  | .leaf a => singleton a
  | .fork l r => union (leaves l) (leaves r)

/-- No taxon appears more than once. -/
@[simp] def Valid : Tree → Prop
  | .empty => True
  | .leaf _ => True
  | .fork l r => Valid l ∧ Valid r ∧ disjoint (leaves l) (leaves r) = true

def validDecidable : (t : Tree) → Decidable (Valid t)
  | .empty => isTrue True.intro
  | .leaf _ => isTrue True.intro
  | .fork l r => by
    letI := validDecidable l
    letI := validDecidable r
    exact inferInstanceAs (Decidable (Valid l ∧ Valid r ∧ disjoint (leaves l) (leaves r) = true))

instance (t : Tree) : Decidable (Valid t) := validDecidable t

/-- The root displays ab|c when a,b are on one side and c on the other. -/
def Cross (q : Triple) (A B : Mask) : Prop :=
  (has A q.1 = true ∧ has A q.2.1 = true ∧ has B q.2.2 = true) ∨
  (has B q.1 = true ∧ has B q.2.1 = true ∧ has A q.2.2 = true)

instance (q : Triple) (A B : Mask) : Decidable (Cross q A B) :=
  inferInstanceAs (Decidable ((_ ∧ _ ∧ _) ∨ (_ ∧ _ ∧ _)))

/-- The number of nodes displaying a triple at their root split. -/
def hits : Tree → Triple → Nat
  | .empty, _ => 0
  | .leaf _, _ => 0
  | .fork l r, q => hits l q + hits r q + if Cross q (leaves l) (leaves r) then 1 else 0

/-- A rooted triple is displayed if some root split separates its pair from its outgroup. -/
def Displays (t : Tree) (q : Triple) : Prop := 0 < hits t q
instance (t : Tree) (q : Triple) : Decidable (Displays t q) :=
  inferInstanceAs (Decidable (0 < hits t q))

def inputA : Tree := (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 5)) (.leaf 4)) (.leaf 3)) (.leaf 1)) (.leaf 2))
def inputB : Tree := (.fork (.fork (.fork (.leaf 0) (.leaf 5)) (.fork (.leaf 1) (.fork (.leaf 2) (.leaf 4)))) (.leaf 3))
def inputC : Tree := (.fork (.fork (.leaf 0) (.leaf 4)) (.fork (.leaf 1) (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5)))))
def inputD : Tree := (.fork (.fork (.leaf 0) (.leaf 1)) (.fork (.leaf 2) (.fork (.leaf 3) (.fork (.leaf 4) (.leaf 5)))))
def witness : Tree := (.fork (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 5)) (.leaf 4)) (.leaf 3)) (.leaf 2)) (.leaf 1))

def profile : List Tree := [inputA, inputB, inputC, inputD]

def validTriples : List Triple :=
  ((List.finRange 6).flatMap fun a => (List.finRange 6).flatMap fun b =>
    (List.finRange 6).map fun c => (a, b, c)).filter
      (fun q => decide (q.1 < q.2.1 ∧ q.2.2 ≠ q.1 ∧ q.2.2 ≠ q.2.1))

def supportFor (P : List Tree) (q : Triple) : Nat :=
  (P.map fun t => if Displays t q then 1 else 0).sum

def support (q : Triple) : Nat := supportFor profile q

def weights : List (Triple × Nat) :=
  [((0, 1, 2), 2),
   ((0, 1, 3), 2),
   ((0, 1, 4), 1),
   ((0, 1, 5), 1),
   ((0, 2, 3), 1),
   ((0, 3, 1), 1),
   ((0, 3, 2), 1),
   ((0, 4, 1), 2),
   ((0, 4, 2), 2),
   ((0, 4, 3), 3),
   ((0, 4, 5), 1),
   ((0, 5, 1), 2),
   ((0, 5, 2), 2),
   ((0, 5, 3), 2),
   ((0, 5, 4), 2),
   ((1, 2, 0), 2),
   ((1, 2, 3), 1),
   ((1, 2, 4), 1),
   ((1, 2, 5), 1),
   ((1, 3, 0), 1),
   ((1, 3, 2), 1),
   ((1, 3, 4), 1),
   ((1, 4, 0), 1),
   ((1, 4, 2), 1),
   ((1, 4, 3), 1),
   ((1, 4, 5), 1),
   ((1, 5, 0), 1),
   ((1, 5, 2), 1),
   ((1, 5, 3), 1),
   ((1, 5, 4), 1),
   ((2, 3, 0), 2),
   ((2, 3, 1), 2),
   ((2, 3, 4), 1),
   ((2, 4, 0), 2),
   ((2, 4, 1), 2),
   ((2, 4, 3), 1),
   ((2, 4, 5), 1),
   ((2, 5, 0), 2),
   ((2, 5, 1), 2),
   ((2, 5, 3), 1),
   ((2, 5, 4), 1),
   ((3, 4, 0), 1),
   ((3, 4, 1), 2),
   ((3, 4, 2), 2),
   ((3, 5, 0), 2),
   ((3, 5, 1), 3),
   ((3, 5, 2), 3),
   ((3, 5, 4), 1),
   ((4, 5, 0), 1),
   ((4, 5, 1), 2),
   ((4, 5, 2), 2),
   ((4, 5, 3), 3)]

def profileScore (P : List Tree) (t : Tree) : Nat :=
  (validTriples.map fun q => supportFor P q * if Displays t q then 1 else 0).sum

def fitScore (t : Tree) : Nat := profileScore profile t

def score (t : Tree) : Nat :=
  (weights.map fun qw => qw.2 * if Displays t qw.1 then 1 else 0).sum

def crossScore (A B : Mask) : Nat :=
  (weights.map fun qw => qw.2 * if Cross qw.1 A B then 1 else 0).sum

def rawScore : Tree → Nat
  | .empty => 0
  | .leaf _ => 0
  | .fork l r => rawScore l + rawScore r + crossScore (leaves l) (leaves r)

/-- The cluster at any vertex, including trivial and full clusters. -/
def HasClade : Tree → Mask → Prop
  | .empty, S => S = 0
  | .leaf a, S => S = singleton a
  | .fork l r, S => S = leaves (.fork l r) ∨ HasClade l S ∨ HasClade r S

def hasCladeDecidable : (t : Tree) → (S : Mask) → Decidable (HasClade t S)
  | .empty, S => inferInstanceAs (Decidable (S = (0 : Mask)))
  | .leaf a, S => inferInstanceAs (Decidable (S = singleton a))
  | .fork l r, S => by
    letI := hasCladeDecidable l S
    letI := hasCladeDecidable r S
    exact inferInstanceAs (Decidable (_ ∨ _ ∨ _))
instance (t : Tree) (S : Mask) : Decidable (HasClade t S) := hasCladeDecidable t S

/-- The four nontrivial clades of the explicit witness. -/
def forcedClades : List Mask := [33, 49, 57, 61]

def bounds : List Nat :=
  [0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 2, 2, 8, 0, 0, 0, 2, 0, 2, 2, 7, 0, 3, 2, 8, 2, 8, 8, 18, 0, 0, 0, 2,
   0, 2, 2, 7, 0, 2, 3, 8, 3, 9, 10, 21, 0, 2, 2, 8, 2, 8, 8, 18, 3, 10, 10, 22, 10, 22, 23, 40]
def upper (S : Mask) : Nat := bounds[S.val]?.getD 0

def avoidingBounds (F : Mask) : List Nat :=
  match F.val with
  | 33 => [0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 2, 2, 8, 0, 0, 0, 2, 0, 2, 2, 7, 0, 3, 2, 8, 2, 8, 8, 18, 0,
           0, 0, 1, 0, 2, 2, 7, 0, 2, 3, 8, 3, 9, 10, 21, 0, 1, 2, 7, 2, 7, 8, 17, 3, 9, 10, 21, 10, 21, 23,
           39]
  | 49 => [0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 2, 2, 8, 0, 0, 0, 2, 0, 2, 2, 7, 0, 3, 2, 8, 2, 8, 8, 18, 0,
           0, 0, 2, 0, 2, 2, 7, 0, 2, 3, 8, 3, 9, 10, 21, 0, 0, 2, 6, 2, 7, 8, 17, 3, 7, 10, 19, 10, 20, 23,
           39]
  | 57 => [0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 2, 2, 8, 0, 0, 0, 2, 0, 2, 2, 7, 0, 3, 2, 8, 2, 8, 8, 18, 0,
           0, 0, 2, 0, 2, 2, 7, 0, 2, 3, 8, 3, 9, 10, 21, 0, 2, 2, 8, 2, 8, 8, 18, 3, 0, 10, 20, 10, 20, 23,
           39]
  | 61 => [0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 2, 2, 8, 0, 0, 0, 2, 0, 2, 2, 7, 0, 3, 2, 8, 2, 8, 8, 18, 0,
           0, 0, 2, 0, 2, 2, 7, 0, 2, 3, 8, 3, 9, 10, 21, 0, 2, 2, 8, 2, 8, 8, 18, 3, 10, 10, 22, 10, 0, 23,
           39]
  | _ => []

def avoidingUpper (F S : Mask) : Nat := (avoidingBounds F)[S.val]?.getD 0

/-- A root cluster separates ab from c. -/
def Separates (S : Mask) (q : Triple) : Prop :=
  has S q.1 = true ∧ has S q.2.1 = true ∧ has S q.2.2 = false
instance (S : Mask) (q : Triple) : Decidable (Separates S q) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The clade-system definition of strict consensus of all score-maximizers. -/
def CommonOptimalClade (P : List Tree) (F : Mask) : Prop :=
  ∀ t, Valid t → leaves t = 63 →
    (∀ u, Valid u → leaves u = 63 → profileScore P u ≤ profileScore P t) →
    HasClade t F

def StarDisplays (P : List Tree) (q : Triple) : Prop :=
  ∃ F, CommonOptimalClade P F ∧ Separates F q

def repeatedProfile (k : Nat) : List Tree := (List.replicate k profile).flatten

def subset (A B : Mask) : Bool := (A.val &&& B.val) == A.val

def Laminar (A B : Mask) : Prop :=
  subset A B = true ∨ subset B A = true ∨ disjoint A B = true
instance (A B : Mask) : Decidable (Laminar A B) := inferInstanceAs (Decidable (_ ∨ _ ∨ _))

def Nontrivial (A : Mask) : Prop := A ∉ ([0, 1, 2, 4, 8, 16, 32, 63] : List Mask)
instance (A : Mask) : Decidable (Nontrivial A) := inferInstanceAs (Decidable (A ∉ _))

/-- Equality of rooted topologies via their nontrivial clusters. -/
def SameTopology (t u : Tree) : Prop :=
  ∀ A, Nontrivial A → (HasClade t A ↔ HasClade u A)

/-- All contractions of the witness, coded by the subset of its four retained edges. -/
abbrev Contraction := Fin 16

def retainedClades (k : Contraction) : List Mask :=
  ((List.finRange 4).filter fun i => ((k.val >>> i.val) &&& 1) == 1).map
    (fun i => forcedClades[i.val]?.getD 0)

def contractionDisplays (k : Contraction) (q : Triple) : Prop :=
  ∃ A ∈ retainedClades k, Separates A q
instance (k : Contraction) (q : Triple) : Decidable (contractionDisplays k q) :=
  inferInstanceAs (Decidable (∃ A ∈ retainedClades k, Separates A q))

def contractionScore (k : Contraction) : Nat :=
  (weights.map fun qw => qw.2 * if contractionDisplays k qw.1 then 1 else 0).sum

/-- An arbitrary rooted contraction is represented by a binary refinement and a
    predicate selecting its retained vertex clusters. Trivial clusters do not affect triples. -/
def RetainedDisplays (t : Tree) (kept : Mask → Bool) (q : Triple) : Prop :=
  ∃ A : Mask, HasClade t A ∧ kept A = true ∧ Separates A q
instance (t : Tree) (kept : Mask → Bool) (q : Triple) :
    Decidable (RetainedDisplays t kept q) :=
  inferInstanceAs (Decidable (∃ A : Mask, HasClade t A ∧ kept A = true ∧ Separates A q))

def retainedScore (t : Tree) (kept : Mask → Bool) : Nat :=
  (weights.map fun qw => qw.2 * if RetainedDisplays t kept qw.1 then 1 else 0).sum

def encodeRetention (a b c d : Bool) : Contraction :=
  ⟨((if a then 1 else 0) + (if b then 2 else 0) +
    (if c then 4 else 0) + (if d then 8 else 0)) % 16, Nat.mod_lt _ (by decide)⟩

def retentionCode (kept : Mask → Bool) : Contraction :=
  encodeRetention (kept 33) (kept 49) (kept 57) (kept 61)

/-- Common clusters over all optimal contraction presentations, including multifurcations.
    The value 40 is the optimal score. -/
def RetainedCommonOptimalClade (F : Mask) : Prop :=
  ∀ t kept, Valid t → leaves t = 63 → retainedScore t kept = 40 →
    HasClade t F ∧ kept F = true

def RetainedStarDisplays (q : Triple) : Prop :=
  ∃ F, RetainedCommonOptimalClade F ∧ Separates F q

def retainedProfileScore (P : List Tree) (t : Tree) (kept : Mask → Bool) : Nat :=
  (validTriples.map fun q => supportFor P q * if RetainedDisplays t kept q then 1 else 0).sum

end TripletStar
