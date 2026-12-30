module
public import WeightedLoss.SearchDefs

@[expose] public section
namespace WeightedLoss

inductive Node (V : Type*) where
  | leaf (label : ℕ)
  | unary (child : V)
  | fork (t : Tag) (left right : V)

def Node.retains {V : Type*} (θ : Switching) (v : V) : Node V → Prop
  | leaf _ => False
  | unary w => v = w
  | fork t l r =>
    (v = l ∧ Satisfied θ t.directLeft) ∨ (v = r ∧ Satisfied θ t.directRight)

def Node.below {V : Type*} (rank : V → ℕ) (n : ℕ) : Node V → Prop
  | leaf _ => True
  | unary w => rank w < n
  | fork _ l r => rank l < n ∧ rank r < n

/-- A bounded acyclic graph whose nonroot vertices have a retained incoming edge
for every choice of parents. Tags record the conditional outgoing edge at a fork. -/
structure Network (V : Type*) where
  root : V
  node : V → Node V
  rank : V → ℕ
  bounded : ∀ v, rank v ≤ rank root
  ordered : ∀ v, (node v).below rank (rank v)
  incoming : ∀ v, v ≠ root → ∀ θ, ∃ u, (node u).retains θ v

def Network.unfolding {V : Type*} (d : Network V) (v : V) : Host :=
  match _he : d.node v with
  | .leaf x => .leaf x
  | .unary w => .unary (d.unfolding w)
  | .fork t l r => .branch t (d.unfolding l) (d.unfolding r)
termination_by d.rank v
decreasing_by
  all_goals
    have h := d.ordered v
    rw [_he] at h
    simp only [Node.below] at h
    omega

def Covered (h : Host) :=
  ∀ k, Subhost h k → ∀ θ, ∃ ys, Access h k ys ∧ Satisfied θ ys

def LocalReady (g : Gene) (h : Host) : Prop :=
  ∀ p ∈ pareto (relaxed g h), ∃ k, Subhost h k ∧
    ∃ a : At g k, a.score = p ∧ ∀ i, ¬ Dispute a.requirements i

def LocalSplit (g : Gene) (h : Host) (i : ℕ) : Prop :=
  ∃ p ∈ pareto (relaxed g h), ∃ k, Subhost h k ∧
    ∃ a : At g k, a.score = p ∧ Dispute a.requirements i

/-- A graph trace uses only the literals below the chosen image of the gene root. -/
inductive LocalSearch (g : Gene) : Host → Set Score → ℕ → Prop
  | stop {h} (p : LocalReady g h) : LocalSearch g h (pareto (relaxed g h)) 1
  | branch {h i a b x y} (p : LocalSplit g h i)
      (u : LocalSearch g (h.assign i false) a x) (v : LocalSearch g (h.assign i true) b y) :
      LocalSearch g h (pareto (a ∪ b)) (x+y+1)

end WeightedLoss
