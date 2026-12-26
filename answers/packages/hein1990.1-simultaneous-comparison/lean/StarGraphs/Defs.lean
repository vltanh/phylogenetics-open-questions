module
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic
@[expose] public section
namespace StarGraphs

def mismatch {A} [DecidableEq A] (a b : A) : ℕ := if a=b then 0 else 1

/-- Unit-cost edit alignment. The first word is the proposed common center. -/
inductive Edit {A} [DecidableEq A] : List A → List A → ℕ → Prop
  | nil : Edit [] [] 0
  | skip {z x n} (b : A) : Edit z x n → Edit z (b::x) (1+n)
  | insert {z x n} (c : A) : Edit z x n → Edit (c::z) x (1+n)
  | pair {z x n} (c b : A) : Edit z x n → Edit (c::z) (b::x) (mismatch c b+n)

inductive Walk {Q A} (e : Q → A → Q → Prop) : Q → List A → Q → Prop
  | nil (u) : Walk e u [] u
  | cons {u v w a x} : e u a v → Walk e v x w → Walk e u (a::x) w

def Tail {Q A} (e : Q → A → Q → Prop) (f : Q → Prop) (u : Q) (d : ℕ) :=
  ∃ x v, Walk e u x v ∧ f v ∧ d=x.length

/-- A block skips a prefix of input symbols, then handles one center symbol. -/
inductive Block {Q A} [DecidableEq A] (e : Q → A → Q → Prop) :
    Q → A → Q → ℕ → Prop
  | insert (u c) : Block e u c u 1
  | pair {u v b} (c) : e u b v → Block e u c v (mismatch c b)
  | skip {u v w c n b} : e u b v → Block e v c w n → Block e u c w (1+n)

inductive Blocks {Q A} [DecidableEq A] (e : Q → A → Q → Prop) (f : Q → Prop) :
    Q → List A → ℕ → Prop
  | stop {u n} : Tail e f u n → Blocks e f u [] n
  | advance {u v c z n m} : Block e u c v n → Blocks e f v z m → Blocks e f u (c::z) (n+m)

/-- Synchronize k input graphs on the same center. Vertices may have different types. -/
inductive Joint {k : ℕ} {Q : Fin k → Type*} {A} [DecidableEq A]
    (e : (i : Fin k) → Q i → A → Q i → Prop) (f : (i : Fin k) → Q i → Prop) :
    ((i : Fin k) → Q i) → List A → ℕ → Prop
  | stop {u : (i : Fin k) → Q i} {d : Fin k → ℕ} : (∀ i, Tail (e i) (f i) (u i) (d i)) → Joint e f u [] (∑ i,d i)
  | advance {u v : (i : Fin k) → Q i} {c : A} {z : List A} {d : Fin k → ℕ} {m : ℕ} : (∀ i, Block (e i) (u i) c (v i) (d i)) →
      Joint e f v z m → Joint e f u (c::z) ((∑ i,d i)+m)

/-- Product graph with all-stay loops removed. -/
inductive Reduced {k : ℕ} {Q : Fin k → Type*} {A} [DecidableEq A]
    (e : (i : Fin k) → Q i → A → Q i → Prop) (f : (i : Fin k) → Q i → Prop) :
    ((i : Fin k) → Q i) → List A → ℕ → Prop
  | stop {u : (i : Fin k) → Q i} {d : Fin k → ℕ} :
      (∀ i, Tail (e i) (f i) (u i) (d i)) → Reduced e f u [] (∑ i,d i)
  | advance {u v : (i : Fin k) → Q i} {c : A} {z : List A} {d : Fin k → ℕ} {m : ℕ} :
      u ≠ v → (∀ i, Block (e i) (u i) c (v i) (d i)) →
        Reduced e f v z m → Reduced e f u (c::z) ((∑ i,d i)+m)

noncomputable def graphCost {Q A} [DecidableEq A] (e : Q → A → Q → Prop) (f : Q → Prop)
    (u : Q) (z : List A) : ℕ := sInf {n | Blocks e f u z n}

/-- At each coordinate the clause can contain either sign, both, or neither. -/
abbrev Clause := List (Bool → Bool)

def holds : Clause → List Bool → Bool
  | [], _ => false
  | _, [] => false
  | a::c, b::z => a b || holds c z

def accepted (c : Clause) (z : List Bool) : Prop := z.length=c.length ∧ holds c z=true

def nonemptyClause (c : Clause) : Prop := ∃ a ∈ c, ∃ b, a b=true

def step (a : Bool → Bool) (s b : Bool) : Bool := s || a b

inductive ClauseRun : Clause → Bool → List Bool → Bool → Prop
  | nil (s) : ClauseRun [] s [] s
  | cons {c s b z t} (a) : ClauseRun c (step a s b) z t → ClauseRun (a::c) s (b::z) t

noncomputable def clauseCost (c : Clause) (z : List Bool) : ℕ := sInf {n | ∃ x, accepted c x ∧ Edit z x n}

noncomputable def score (cs : List Clause) (z : List Bool) : ℕ := (cs.map (fun c => clauseCost c z)).sum
def violations (cs : List Clause) (z : List Bool) : ℕ :=
  (cs.map (fun c => if holds c z then 0 else 1)).sum

def pin (n : ℕ) (b : Bool) : Clause := (fun a => a==b)::List.replicate n (fun _ => false)
def padded (cs : List Clause) (r n : ℕ) : List Clause :=
  (List.replicate r cs).flatten ++ [pin n false,pin n true]

end StarGraphs
