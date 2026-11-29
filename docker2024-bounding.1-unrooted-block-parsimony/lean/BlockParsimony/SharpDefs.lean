import BlockParsimony.Defs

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

def fanGoodEdges {q : ℕ} (i₀ : Fin q) : Finset (FanEdge q) :=
  Finset.univ.filter (fun e => match e with | .right i => i = i₀ | _ => True)

def fanBadEdges {q : ℕ} (i₀ : Fin q) : Finset (FanEdge q) :=
  Finset.univ.filter (fun e => match e with | .left i => i = i₀ | _ => True)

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
      (.cons (.one i) (Or.inl ⟨rfl, rfl⟩) (.nil (.one i))))

def fanGoodRootPath {q : ℕ} (i₀ : Fin q) : ∀ v, Walk (fan q) v .left
  | .left => .nil .left
  | .middle i => .cons (.left i) (Or.inr ⟨rfl, rfl⟩) (.nil .left)
  | .zero i => .cons (.zero i) (Or.inr ⟨rfl, rfl⟩)
      (.cons (.left i) (Or.inr ⟨rfl, rfl⟩) (.nil .left))
  | .right => .cons (.right i₀) (Or.inr ⟨rfl, rfl⟩)
      (.cons (.left i₀) (Or.inr ⟨rfl, rfl⟩) (.nil .left))
  | .one i => .cons (.one i) (Or.inr ⟨rfl, rfl⟩)
      (.cons (.right i₀) (Or.inr ⟨rfl, rfl⟩)
        (.cons (.left i₀) (Or.inr ⟨rfl, rfl⟩) (.nil .left)))

def fanBadRootPath {q : ℕ} (i₀ : Fin q) : ∀ v, Walk (fan q) v .right
  | .right => .nil .right
  | .middle i => .cons (.right i) (Or.inl ⟨rfl, rfl⟩) (.nil .right)
  | .zero i => .cons (.zero i) (Or.inr ⟨rfl, rfl⟩)
      (.cons (.right i) (Or.inl ⟨rfl, rfl⟩) (.nil .right))
  | .one i => .cons (.one i) (Or.inr ⟨rfl, rfl⟩) (.nil .right)
  | .left => .cons (.left i₀) (Or.inl ⟨rfl, rfl⟩)
      (.cons (.right i₀) (Or.inl ⟨rfl, rfl⟩) (.nil .right))

end BlockParsimony
