module
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Find
public import Mathlib.Order.Lattice.Nat
@[expose] public section
namespace EditDetour

def prepend {A} : Option A → List A → List A
  | none, xs => xs
  | some a, xs => a::xs

def armCost {A} [DecidableEq A] (z : A) : Option A → Nat
  | none => 1
  | some a => if z = a then 0 else 1

/-- Align a center (first string) with one observed endpoint. -/
inductive Arm {A} [DecidableEq A] : List A → List A → Nat → Prop
  | nil : Arm [] [] 0
  | skip {z x n} (a : A) : Arm z x n → Arm z (a::x) (1+n)
  | emit {z x n} (c : A) (a : Option A) : Arm z x n → Arm (c::z) (prepend a x) (armCost c a+n)

/-- The center is the third row. An endpoint-only column consumes just one
endpoint. Two such columns model a skipped letter on each arm at the same position. -/
inductive Fork {A} [DecidableEq A] (regular : Bool) : List A → List A → List A → Nat → Prop
  | nil : Fork regular [] [] [] 0
  | left {x y z n} (a : A) : Fork regular x y z n → Fork regular (a::x) y z (1+n)
  | right {x y z n} (b : A) : Fork regular x y z n → Fork regular x (b::y) z (1+n)
  | emit {x y z n} (c : A) (a b : Option A)
      (supported : regular = true → a ≠ none ∨ b ≠ none) : Fork regular x y z n →
      Fork regular (prepend a x) (prepend b y) (c::z) (armCost c a+armCost c b+n)

noncomputable def edit {A} [DecidableEq A] (z x : List A) : Nat := sInf {n | Arm z x n}

inductive Walk {Q A} (e : Q → A → Q → Prop) : Q → List A → Q → Prop
  | nil (q) : Walk e q [] q
  | cons {q r s a xs} : e q a r → Walk e r xs s → Walk e q (a::xs) s

inductive Run {Q A} (e : Q → Option A → Q → Prop) : Q → List A → Q → Prop
  | nil (q) : Run e q [] q
  | cons {q r s xs} (a : Option A) : e q a r → Run e r xs s → Run e q (prepend a xs) s

def consume {Q A} (e : Q → A → Q → Prop) (u : Q) : Option A → Q → Prop
  | none, v => u = v
  | some a, v => e u a v

abbrev Vertex (Q R : Type*) := Q × R × Nat

inductive ProductEdge {Q R A} [DecidableEq A] (g : Q → A → Q → Prop) (h : R → A → R → Prop) :
    Vertex Q R → Option A → Vertex Q R → Prop
  | left {u u' v a t} : g u a u' → ProductEdge g h (u,v,t+1) none (u',v,t)
  | right {u v v' b t} : h v b v' → ProductEdge g h (u,v,t+1) none (u,v',t)
  | emit {u u' v v' t} (c : A) (a b : Option A) : consume g u a u' → consume h v b v' →
      ProductEdge g h (u,v,t+(armCost c a+armCost c b)) (some c) (u',v',t)

def leftPart {n k : Nat} (p : Fin (n+1) × Fin (k+1)) : List Bool :=
  List.replicate p.1.val false ++ List.replicate p.2.val true

def rightPart {n k : Nat} (p : Fin (n+1) × Fin (k+1)) : List Bool :=
  List.replicate (n-p.1.val) false ++ List.replicate (k-p.2.val) true

def accepts {Q A} (e : Q → Option A → Q → Prop) (start final : Q → Prop) (z : List A) :=
  ∃ u v, start u ∧ final v ∧ Run e u z v

abbrev Cell (n k : Nat) := Fin (n+1) × Fin (k+1)

/-- Remaining source zeroes and remaining edit budget. -/
def ballEdge (n k : Nat) (p : Cell n k) (c : Option Bool) (q : Cell n k) : Prop :=
  match c with
  | none => p.1.val = q.1.val+1 ∧ p.2.val = q.2.val+1
  | some z => (p.1.val = q.1.val ∧ p.2.val = q.2.val+1) ∨
      (p.1.val = q.1.val+1 ∧ p.2.val = q.2.val+armCost z (some false))

end EditDetour

namespace EditDetourChallenge
open EditDetour

theorem pair_optimum {A} [DecidableEq A] (z x : List A) :
    Arm z x (edit z x) ∧ ∀ c, Arm z x c → edit z x ≤ c := by
  sorry

theorem fork_optimum {A} [DecidableEq A] (z x y : List A) :
    Fork false x y z (edit z x + edit z y) ∧
      ∀ n, Fork false x y z n → edit z x + edit z y ≤ n := by
  sorry

theorem unrestricted {A} [DecidableEq A] (X Y : List A → Prop) (z : List A) (B : Nat) :
    (∃ x y, X x ∧ Y y ∧ edit z x + edit z y ≤ B) ↔
      ∃ x y v d, X x ∧ Y y ∧ v.Sublist z ∧ Fork true x y v d ∧
        d+2*(z.length-v.length) ≤ B := by
  sorry

theorem one_slack {A} [DecidableEq A] (X Y : List A → Prop) (D : Nat)
    (lower : ∀ x y, X x → Y y → D ≤ edit x y) (z : List A) :
    (∃ x y, X x ∧ Y y ∧ edit z x + edit z y ≤ D+1) ↔
      ∃ x y d, X x ∧ Y y ∧ Fork true x y z d ∧ d ≤ D+1 := by
  sorry

theorem two_slack {A} [DecidableEq A] (a : A) :
    Fork false [] [] [a] 2 ∧ ∀ d, ¬ Fork true [] [] [a] d := by
  sorry

theorem graph_language {Q R A} [DecidableEq A] (g : Q → A → Q → Prop) (h : R → A → R → Prop)
    (u u' : Q) (v v' : R) (B : Nat) (z : List A) :
    (∃ t, Run (ProductEdge g h) (u,v,B) z (u',v',t)) ↔
      ∃ x y, Walk g u x u' ∧ Walk h v y v' ∧ edit z x + edit z y ≤ B := by
  sorry

theorem acyclic {Q R A} [DecidableEq A] {g : Q → A → Q → Prop} {h : R → A → R → Prop}
    (U : Q → Nat) (V : R → Nat) (gu : ∀ a c b, g a c b → U b < U a)
    (hv : ∀ a c b, h a c b → V b < V a) {p q : Vertex Q R} {c : Option A}
    (e : ProductEdge g h p c q) :
    U q.1 + V q.2.1 + q.2.2 < U p.1 + V p.2.1 + p.2.2 := by
  sorry

theorem state_lower {Q} [Fintype Q] (n k : Nat) (e : Q → Option Bool → Q → Prop)
    (start final : Q → Prop)
    (recognizes : ∀ z, accepts e start final z ↔
      edit z (List.replicate n false) + edit z (List.replicate n false) ≤ 2*k) :
    (n+1)*(k+1) ≤ Fintype.card Q := by
  sorry

theorem state_upper (n k : Nat) :
    ∃ (e : Cell n k → Option Bool → Cell n k → Prop) (start final : Cell n k → Prop),
      (∀ z, accepts e start final z ↔
        edit z (List.replicate n false) + edit z (List.replicate n false) ≤ 2*k) ∧
      Fintype.card (Cell n k) = (n+1)*(k+1) := by
  sorry

end EditDetourChallenge
