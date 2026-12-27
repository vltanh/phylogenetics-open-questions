module

public import PathAttachment.StatementDense

@[expose] public section

noncomputable section

namespace PathAttachment

inductive VertexRole where
  | source
  | branch
  | hybrid
  | sink

instance instDecidableEqVertexRole : DecidableEq VertexRole := by
  intro a b
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

noncomputable def inDegree {V : Type*} [Fintype V]
    (arc : V → V → Prop) (v : V) : ℕ := by
  classical
  exact ∑ u, if arc u v then 1 else 0

noncomputable def outDegree {V : Type*} [Fintype V]
    (arc : V → V → Prop) (v : V) : ℕ := by
  classical
  exact ∑ u, if arc v u then 1 else 0

noncomputable def roleCount {V : Type*} [Fintype V]
    (role : V → VertexRole) (r : VertexRole) : ℕ := by
  classical
  exact ∑ v, if role v = r then 1 else 0

def requiredIn : VertexRole → ℕ
  | .source => 0
  | .branch => 1
  | .hybrid => 2
  | .sink => 1

def requiredOut : VertexRole → ℕ
  | .source => 1
  | .branch => 2
  | .hybrid => 1
  | .sink => 0

def BinaryDegrees {V : Type*} [Fintype V]
    (arc : V → V → Prop) (role : V → VertexRole) : Prop :=
  ∀ v, inDegree arc v = requiredIn (role v) ∧
       outDegree arc v = requiredOut (role v)

def ladderNatArc (k u v : ℕ) : Prop :=
  (u < k ∧ v = k + (u - 1)) ∨
    (k ≤ u ∧ u + 1 < 2 * k ∧ v = u + 1)

def ladderArc (k : ℕ) (u v : Fin (2 * k)) : Prop :=
  ladderNatArc k u.val v.val

def ladderRole (k : ℕ) (v : Fin (2 * k)) : VertexRole :=
  if v.val < k then .source
  else if v.val + 1 < 2 * k then .hybrid else .sink

end PathAttachment
