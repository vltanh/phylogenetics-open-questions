module

public import ThresholdCutoff.Defs

@[expose] public section

namespace ThresholdCutoff

abbrev Rel (X : Type) := X → X → X → X → Prop

variable {X : Type}

def Distinct (a b c e : X) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e ∧ c ≠ e

def width (d : Distance X) (a b c e : X) : ℚ :=
  quartetWidth d ⟨a,b,c,e⟩

def Display (D : Distance X) (a b c e : X) : Prop :=
  Distinct a b c e ∧ D a b + D c e < min (D a c + D b e) (D a e + D b c)

def Input (d : Distance X) (q : ℚ) (a b c e : X) : Prop :=
  Distinct a b c e ∧ admitted d q ⟨a,b,c,e⟩

def TreeIneq (D : Distance X) : Prop :=
  ∀ a b c e, D a b + D c e ≤ max (D a c + D b e) (D a e + D b c)

def SymmDist (D : Distance X) : Prop := ∀ a b, D a b = D b a

def Margin (D : Distance X) (δ : ℚ) : Prop :=
  ∀ a b c e, Distinct a b c e →
    D a b + D c e + 4 * δ < min (D a c + D b e) (D a e + D b c) ∨
    D a c + D b e + 4 * δ < min (D a b + D c e) (D a e + D b c) ∨
    D a e + D b c + 4 * δ < min (D a b + D c e) (D a c + D b e)

inductive Deduce (Q : Rel X) : Rel X where
  | input {a b c e} : Q a b c e → Deduce Q a b c e
  | swap {a b c e} : Deduce Q a b c e → Deduce Q b a c e
  | flip {a b c e} : Deduce Q a b c e → Deduce Q c e a b
  | first {a b c d e} : Deduce Q a b c d → Deduce Q a c d e → b ≠ e →
      Deduce Q a b c e
  | second {a b c d e} : Deduce Q a b c d → Deduce Q a c d e → b ≠ e →
      Deduce Q a b d e
  | third {a b c d e} : Deduce Q a b c d → Deduce Q a c d e → b ≠ e →
      Deduce Q b c d e
  | fan {a b c d e} : Deduce Q a b c d → Deduce Q a b c e → d ≠ e →
      Deduce Q a b d e

def Resolves (Q : Rel X) (a b c e : X) : Prop :=
  Q a b c e ∨ Q a c b e ∨ Q a e b c

def Complete (Q : Rel X) : Prop :=
  ∀ a b c e, Distinct a b c e → Resolves (Deduce Q) a b c e

def Conflict (Q : Rel X) : Prop :=
  ∃ a b c e, Deduce Q a b c e ∧ Deduce Q a c b e

def Success (d : Distance X) (q : ℚ) : Prop :=
  Complete (Input d q) ∨ Conflict (Input d q)

def Sound (D : Distance X) (Q : Rel X) : Prop :=
  ∀ a b c e, Q a b c e → Display D a b c e

/-- A deletion order for cherry quartets. Each new split is supported by
one representative in each of the two old branches adjacent to the cherry. -/
inductive Cherry [DecidableEq X] (D : Distance X) (Q : Rel X) : Finset X → Prop where
  | base {S : Finset X} : S.card ≤ 3 → Cherry D Q S
  | step {S : Finset X} {x y a b} : Cherry D Q S → x ∉ S → y ∈ S → a ∈ S → b ∈ S →
      Q x y a b →
      (∀ z ∈ S, z ≠ y → z ≠ a → z ≠ b → Display D y a b z ∨ Display D y b a z) →
      Cherry D Q (insert x S)

/-- The branch partition at an edge attaining maximum minimum witness diameter. -/
structure Barrier (D : Distance X) (depth : ℚ) (f : X → Fin 4) : Prop where
  onto : Function.Surjective f
  lower : ∀ a b c e, Distinct (f a) (f b) (f c) (f e) → depth ≤ width D a b c e
  cluster : ∀ a b c e, Display D a b c e → f a ≠ f b → f a ≠ f c → f b ≠ f c →
    f e = f c ∨ Distinct (f a) (f b) (f c) (f e)

def MayFit {E : Type} (d : Distance X) (path : X → X → Finset E) (q t : ℚ) : Prop :=
  q ≤ t ∧ ∃ u r, feasibleCompletion d path q t r u

/-- Every nonempty induced subgraph has a simplicial vertex. -/
def HasElimination (d : Distance X) (r : ℚ) : Prop :=
  ∀ S : Finset X, S.Nonempty → ∃ x ∈ S,
    ∀ y ∈ S, ∀ z ∈ S, y ≠ z → thresholdEdge d r x y →
      thresholdEdge d r x z → thresholdEdge d r y z

def Certificate [Fintype X] [DecidableEq X] (D d : Distance X) (q : ℚ) : Prop :=
  Cherry D (fun a b c e => Display D a b c e ∧ width d a b c e ≤ q) Finset.univ

def Clique (d : Distance X) (q : ℚ) (S : Finset X) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → d x y ≤ q

def MaxClique (d : Distance X) (q : ℚ) (S : Finset X) : Prop :=
  Clique d q S ∧ ∀ U, S ⊆ U → Clique d q U → U ⊆ S

def Covered (family : Finset X → Prop) (a b c e : X) : Prop :=
  ∃ S, family S ∧ a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ e ∈ S

def Determines (D : Distance X) (family : Finset X → Prop) : Prop :=
  ∀ F : Distance X, SymmDist F → TreeIneq F →
    (∀ a b c e, Display D a b c e → Covered family a b c e → Display F a b c e) →
    Display D = Display F

end ThresholdCutoff
