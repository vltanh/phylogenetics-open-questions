module

public import JointAncestry.Defs

@[expose] public section
noncomputable section
open scoped Classical
namespace JointAncestry

inductive Change (I C : Type*)
  | keep
  | delete
  | duplicate (origin : C)
  | transfer (donor : I) (origin : C)
  deriving Fintype

/-- Parents are chosen per individual. Transfers and copy changes act per slot. -/
structure Events (I C : Type*) where
  hybrid : I → Option I
  migrant : I → Option I
  copies : I × C → Change I C

def parent {I C : Type*} (v : I → I) (e : Events I C) (x : I) : I :=
  (e.migrant x).getD ((e.hybrid x).getD (v x))

def jointMap {I C : Type*} (v : I → I) (e : Events I C) : Routing (I × C) :=
  fun s => match e.copies s with
    | .keep => some (parent v e s.1,s.2)
    | .delete => none
    | .duplicate k => some (parent v e s.1,k)
    | .transfer i k => some (i,k)

def vertical {I C : Type*} (v : I → I) : Routing (I × C) :=
  fun s => some (v s.1,s.2)

def untouched {I C : Type*} (e : Events I C) (s : I × C) : Prop :=
  e.hybrid s.1 = none ∧ e.migrant s.1 = none ∧ e.copies s = .keep

def marked {I C : Type*} (k : C) : Set (I × C) := {s | s.2 = k}

abbrev Panel (S A : Type*) := S → Option (A → Bool)

def extract {S A : Type*} (i : A) (g : Panel S A) : Genome S :=
  fun s => (g s).map (fun w => w i)

def linked {S A : Type*} (g : Panel S A) (u : Routing S)
    (b : A → S → Bool) : Panel S A :=
  fun s => ((u s).bind g).map (fun w i => Bool.xor (w i) (b i s))

def panelLaw {S A : Type*} [Fintype S] [Fintype A] (p : Law (Panel S A))
    (m : Law (A → S → Bool)) : List (Law (Routing S)) → Law (Panel S A)
  | [] => p
  | r :: t => bind (panelLaw p m t) fun g => bind r fun u => push m (linked g u)


end JointAncestry
end
