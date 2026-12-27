module

public import ReflectiveLevel.KernelDefs

set_option autoImplicit false

@[expose] public section

namespace ReflectiveLevel.Hard

open Finset Relation

open Sum

abbrev Block (V : Type) := Fin 4 × V
abbrev Copy (V : Type) := Bool × Block V
abbrev Zone (V : Type) := Option (Copy V)
abbrev Mob (V D : Type) := Copy V ⊕ Copy D
abbrev Fixed (V : Type) (n : ℕ) := Zone V × Fin n
abbrev Label (V D : Type) (n : ℕ) := Fixed V n ⊕ Mob V D
abbrev Slot (V : Type) (n : ℕ) := Bool × Bool × Bool × Block V × Fin (n+1)

variable {V D X Y : Type} {n : ℕ}

def Cover (G : D → Bool → V) (A : Finset V) := ∀ e, ∃ b, G e b ∈ A

def coverAt (G : D → Bool → V) (k : ℕ) := ∃ A : Finset V, A.card ≤ k ∧ Cover G A

def endpoint (G : D → Bool → V) (e : Copy D) (b : Bool) : Copy V :=
  (e.1, e.2.1, G e.2.2 b)

def site (G : D → Bool → V) : Mob V D → Bool → Copy V
  | inl v, _ => v
  | inr e, b => endpoint G e b

def allowed (G : D → Bool → V) (x : Mob V D) (z : Zone V) :=
  z = none ∨ ∃ b, z = some (site G x b)

def comb (n : ℕ) : Profile (Fin n) :=
  fun i j k => DistinctTriple i j k ∧ k < i ∧ k < j

def product [DecidableEq X] (T : Profile X) (U : Profile Y) : Profile (X × Y) :=
  fun a b c => DistinctTriple a b c ∧
    if a.1 = b.1 ∧ a.1 = c.1 then U a.2 b.2 c.2 else a.1 = b.1 ∨ T a.1 b.1 c.1

def split (U : Profile X) := product (fun (_ _ _ : Bool) => False) U

noncomputable def skeleton (U : Profile (Block V)) (n : ℕ) : Profile (Slot V n) := by
  classical
  exact split (split (split (product U (comb (n+1)))))

def anchor (d : V) : Zone V → Fin (n+1) → Slot V n
  | none, i => (false,true,false,(0,d),i)
  | some v, i => (false,false,v.1,v.2,i)

def fixed (d : V) (a : Fixed V n) := anchor d a.1 a.2.castSucc

def port (d : V) (n : ℕ) (z : Zone V) := anchor d z (Fin.last n)

def project (d : V) (σ : Mob V D → Zone V) : Label V D n → Slot V n
  | inl t => fixed d t
  | inr m => port d n (σ m)

def crowded : Label V D n → Label V D n → Label V D n → Prop
  | inr _, inr _, _ => True
  | inr _, _, inr _ => True
  | _, inr _, inr _ => True
  | _, _, _ => False

def Input (G : D → Bool → V) (d : V) (U : Profile (Block V)) (n : ℕ) : Profile (Label V D n) :=
  fun i j k => DistinctTriple i j k ∧ (crowded i j k ∨
    ∃ σ : Mob V D → Zone V, (∀ m, allowed G m (σ m)) ∧
      skeleton U n (project d σ i) (project d σ j) (project d σ k))

def threshold (V D : Type) [Fintype V] [Fintype D] (k : ℕ) :=
  Fintype.card (Mob V D) + 4 * k + 3

def span (V D : Type) [Fintype V] [Fintype D] (k : ℕ) :=
  sides (threshold V D k) + 1

def Instance [Fintype V] [Fintype D] (G : D → Bool → V) (d : V) (U : Profile (Block V)) (k : ℕ) :=
  Input G d U (span V D k)

def table [Fintype V] [Fintype D] (G : D → Bool → V) (d : V)
    (order : Block V → Fin (n+1)) (k : ℕ) :=
  Instance G d (fun i j l => comb (n+1) (order i) (order j) (order l)) k

end ReflectiveLevel.Hard
