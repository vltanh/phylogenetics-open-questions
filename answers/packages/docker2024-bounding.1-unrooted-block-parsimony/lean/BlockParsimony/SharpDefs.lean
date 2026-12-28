import BlockParsimony.Defs
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.DeriveFintype

namespace BlockParsimony

inductive FanVertex (q : ℕ)
  | left | right
  | middle (i : Fin q)
  | zero (i : Fin q)
  | one (i : Fin q)
  deriving DecidableEq, Fintype

inductive FanEdge (q : ℕ)
  | left (i : Fin q)
  | right (i : Fin q)
  | zero (i : Fin q)
  | one (i : Fin q)
  deriving DecidableEq, Fintype

def fan (q : ℕ) : Incidence (FanVertex q) (FanEdge q) where
  tail e := match e with
    | .left _ => .left
    | .right i => .middle i
    | .zero i => .middle i
    | .one _ => .right
  head e := match e with
    | .left i => .middle i
    | .right _ => .right
    | .zero i => .zero i
    | .one i => .one i

def fanIndex {q : ℕ} : FanEdge q → Fin q
  | .left i | .right i | .zero i | .one i => i

noncomputable def fanGoodEdges {q : ℕ} (i₀ : Fin q) : Finset (FanEdge q) := by
  classical
  exact Finset.univ.filter (fun e => match e with | .right i => i = i₀ | _ => True)

noncomputable def fanBadEdges {q : ℕ} (i₀ : Fin q) : Finset (FanEdge q) := by
  classical
  exact Finset.univ.filter (fun e => match e with | .left i => i = i₀ | _ => True)

def fanAllowed {q : ℕ} : FanVertex q → Set Bool
  | .zero _ => {false}
  | .one _ => {true}
  | _ => Set.univ

def fanGoodColor {q : ℕ} : FanVertex q → Bool
  | .right | .one _ => true
  | _ => false

def fanBadColor {q : ℕ} : FanVertex q → Bool
  | .one _ => true
  | _ => false

def fanPairPath {q : ℕ} (i : Fin q) : Walk (fan q) (.zero i) (.one i) :=
  .cons (.zero i) (Or.inr ⟨rfl, rfl⟩)
    (.cons (.right i) (Or.inl ⟨rfl, rfl⟩)
      (.cons (.one i) (Or.inl ⟨rfl, rfl⟩) (.nil (FanVertex.one i))))

def fanGoodRootPath {q : ℕ} (i₀ : Fin q) : ∀ v, Walk (fan q) v .left
  | .left => .nil (FanVertex.left : FanVertex q)
  | .middle i => .cons (.left i) (Or.inr ⟨rfl, rfl⟩) (.nil (FanVertex.left : FanVertex q))
  | .zero i => .cons (.zero i) (Or.inr ⟨rfl, rfl⟩)
      (.cons (.left i) (Or.inr ⟨rfl, rfl⟩) (.nil (FanVertex.left : FanVertex q)))
  | .right => .cons (.right i₀) (Or.inr ⟨rfl, rfl⟩)
      (.cons (.left i₀) (Or.inr ⟨rfl, rfl⟩) (.nil (FanVertex.left : FanVertex q)))
  | .one i => .cons (.one i) (Or.inr ⟨rfl, rfl⟩)
      (.cons (.right i₀) (Or.inr ⟨rfl, rfl⟩)
        (.cons (.left i₀) (Or.inr ⟨rfl, rfl⟩) (.nil (FanVertex.left : FanVertex q))))

def fanBadRootPath {q : ℕ} (i₀ : Fin q) : ∀ v, Walk (fan q) v .right
  | .right => .nil (FanVertex.right : FanVertex q)
  | .middle i => .cons (.right i) (Or.inl ⟨rfl, rfl⟩) (.nil (FanVertex.right : FanVertex q))
  | .zero i => .cons (.zero i) (Or.inr ⟨rfl, rfl⟩)
      (.cons (.right i) (Or.inl ⟨rfl, rfl⟩) (.nil (FanVertex.right : FanVertex q)))
  | .one i => .cons (.one i) (Or.inr ⟨rfl, rfl⟩) (.nil (FanVertex.right : FanVertex q))
  | .left => .cons (.left i₀) (Or.inl ⟨rfl, rfl⟩)
      (.cons (.right i₀) (Or.inl ⟨rfl, rfl⟩) (.nil (FanVertex.right : FanVertex q)))

end BlockParsimony
