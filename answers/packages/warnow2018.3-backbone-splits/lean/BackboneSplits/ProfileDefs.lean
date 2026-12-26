module
public import BackboneSplits.SourceDefs

@[expose] public section
namespace BackboneSplits
open Finset
variable {α : Type*} [DecidableEq α]

instance (T : SplitFamily α) (C : Finset α) (x : α) (e : Finset α) :
    Decidable (Attaches T C x e) := by
  unfold Attaches
  infer_instance

instance (z : α) (e f : Finset α) : Decidable (towards z e f) := by
  unfold towards
  infer_instance

def edgeTest (C S : Finset α) (b : α) (B : SplitFamily α) (f d : Finset α) : Prop :=
  ∀ z ∈ d,
    (∃ e ∈ B, restrictSplit C S b e = d ∧ towards z e f) ∧
    (∃ e ∈ B, restrictSplit C S b e = d ∧ towards b e f)

instance (C S : Finset α) (b : α) (B : SplitFamily α) (f d : Finset α) :
    Decidable (edgeTest C S b B f d) := by
  unfold edgeTest
  infer_instance

def observed (C : Finset α) (B : SplitFamily α) (x : α) (q : Source α) (f : Finset α) : Prop :=
  let S := C ∩ q.leaves
  x ∈ q.leaves → 3 ≤ S.card → ∀ b ∈ S, ∀ d ∈ BackboneSplits.restrict C S b B,
    Attaches (BackboneSplits.restrict q.leaves (insert x S) b q.tree) S x d → edgeTest C S b B f d

instance (C : Finset α) (B : SplitFamily α) (x : α) (q : Source α) (f : Finset α) :
    Decidable (observed C B x q f) := by
  unfold observed
  dsimp only
  infer_instance

def profileChoices (C : Finset α) (B : SplitFamily α) (P : Finset (Source α)) (x : α) :
    SplitFamily α :=
  B.filter fun f => ∀ q ∈ P, observed C B x q f

def profilePool (V : Finset α) (p : Source α) (P : Finset (Source α)) : SplitFamily α :=
  let A := profileChoices p.leaves p.tree P
  if ∀ x ∈ V \ p.leaves, (A x).Nonempty then
    prune V p.anchor (screen V P (enumerate V p.leaves p.tree A))
  else ∅

end BackboneSplits
