module

public import MuFingerprint.StripDefs

@[expose] public section

namespace MuFingerprint

def succs {X : Type*} : {n : ℕ} → Network X n → Fin n → Finset (Fin n)
  | _, .empty, i => Fin.elim0 i
  | _, .snoc N _ c, i =>
    Fin.lastCases (c.map Fin.castSuccEmb) (fun j => (succs N j).map Fin.castSuccEmb) i

def markAt {X : Type*} : {n : ℕ} → Network X n → Fin n → Option X
  | _, .empty, i => Fin.elim0 i
  | _, .snoc N a _, i => Fin.lastCases a (markAt N) i

def indexed {X : Type*} : {n : ℕ} → Network X n → Network ℕ n
  | _, .empty => .empty
  | n+1, .snoc N _ c => .snoc (indexed N) (some n) c

def nodeCount {X : Type*} {n : ℕ} (N : Network X n) (x z : Fin n) : ℕ :=
  eval (indexed N) (fun k => if k = z.val then 1 else 0) x

def Branch {X : Type*} {n : ℕ} (N : Network X n) : Fin n → List (Fin n) → Fin n → Prop
  | r, [], z => r = z
  | r, y :: ys, z => (∀ u, y ∈ succs N u ↔ u = r) ∧ Branch N y ys z

structure Forest {X G : Type*} {n : ℕ} (N : Network X n) (L : Layout X G) where
  root : G → Fin n
  leaf : X → Fin n
  tail : X → List (Fin n)
  labelled : ∀ v i, markAt N v = some i ↔ v = leaf i
  route : ∀ i, Branch N (root (L.group i)) (tail i) (leaf i)
  unique : ∀ i, (tail i).Nodup
  contiguous : ∀ x g, ∃ a b : ℤ, ∀ i, L.group i = g →
    (x ∈ tail i ↔ a ≤ L.pos i ∧ L.pos i ≤ b)

end MuFingerprint
