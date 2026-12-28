module

public import BlobQueries.SchedulerDefs

@[expose] public section

noncomputable section

namespace BlobQueries.Consensus

open Finset

variable {α H : Type} [DecidableEq α]

/-- The positions b and c certify a successful vote for a. -/
structure Triple (α : Type) where
  a : Finset α
  b : Finset α
  c : Finset α

def Triple.blocks (t : Triple α) : Finset (Finset α) := {t.a, t.b, t.c}

structure Triple.Valid (t : Triple α) (P : Finset (Finset α)) : Prop where
  ha : t.a ∈ P
  hb : t.b ∈ P
  hc : t.c ∈ P
  hab : t.a ≠ t.b
  hac : t.a ≠ t.c
  hbc : t.b ≠ t.c

def Triple.keep (t : Triple α) (s : Answer) : Finset (Finset α) :=
  (picked s t.a t.b t.c).toFinset

variable [Policy α]

def Triple.req (t : Triple α) (x r : α) : QuartetRequest α := askAt x r t.a t.b t.c

def Triple.checks (t : Triple α) (x r : α) (P : Finset (Finset α)) :
    List (QuartetRequest α) :=
  (Policy.order (P \ t.blocks)).map (askAt x r t.a t.b)

def Triple.verify (t : Triple α) (x r : α) (P : Finset (Finset α)) :
    OracleProgram (QuartetRequest α) (Finset (Finset α)) :=
  (programTest (t.checks x r P)).bind fun ok => .done (if ok then {t.a} else ∅)

def Triple.finish (t : Triple α) (x r : α) (P : Finset (Finset α)) :
    Answer → OracleProgram (QuartetRequest α) (Finset (Finset α))
  | .first => t.verify x r P
  | .second => (Triple.mk t.b t.a t.c).verify x r P
  | .third => (Triple.mk t.c t.a t.b).verify x r P
  | .unresolved => .done ∅

def Triple.fits (t : Triple α) (P C : Finset (Finset α)) : Prop :=
  t.Valid P ∧ if C.card ≤ 3 then C ⊆ t.blocks else t.blocks ⊆ C

def select (P C : Finset (Finset α)) : Triple α :=
  match (Policy.order C ++ Policy.order (P \ C)).take 3 with
  | [a,b,c] => ⟨a,b,c⟩
  | _ => ⟨∅,∅,∅⟩

def Triple.remaining (t : Triple α) (C : Finset (Finset α)) (s : Answer) :=
  (C \ t.blocks) ∪ t.keep s

/-- A tournament with a final vote padded to three branches, followed by
verification using the two witnesses supplied by the last vote. -/
def probe (x r : α) (P : Finset (Finset α)) :
    Nat → Finset (Finset α) → OracleProgram (QuartetRequest α) (Finset (Finset α)) :=
  Nat.rec (fun _ => .done ∅) (fun _ recur C =>
    let t := select P C
    .ask (t.req x r) fun s =>
      if C.card ≤ 3 then t.finish x r P s else recur (t.remaining C s))

def winner (x r : α) (P : Finset (Finset α)) :=
  probe x r P P.card P

end BlobQueries.Consensus
