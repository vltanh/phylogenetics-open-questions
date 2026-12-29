module
public import WeightedLoss.Defs

@[expose] public section
namespace WeightedLoss

def Tag.vars : Tag → Finset ℕ
  | solid => ∅
  | optionalLeft x | optionalRight x => {x.1}

def Host.vars : Host → Finset ℕ
  | .leaf _ => ∅
  | .unary h => h.vars
  | .branch t l r => t.vars ∪ (l.vars ∪ r.vars)

def Tag.resolve (i : ℕ) (b : Bool) (t : Tag) (l r : Host) : Host :=
  match t with
  | .solid => .branch .solid l r
  | .optionalLeft x =>
    if x.1 = i then (if b = x.2 then .branch .solid l r else r) else .branch t l r
  | .optionalRight x =>
    if x.1 = i then (if b = x.2 then .branch .solid l r else l) else .branch t l r

def Host.assign (i : ℕ) (b : Bool) : Host → Host
  | .leaf x => .leaf x
  | .unary h => .unary (h.assign i b)
  | .branch t l r => t.resolve i b (l.assign i b) (r.assign i b)

/-- Requirements for retaining a particular occurrence of a subhost. -/
inductive Access : Host → Host → List Literal → Prop
  | here (h : Host) : Access h h []
  | unary {h k xs} (p : Access h k xs) : Access (.unary h) k xs
  | left {l r k xs} {t : Tag} (p : Access l k xs) :
      Access (.branch t l r) k (xs ++ t.directLeft)
  | right {l r k xs} {t : Tag} (p : Access r k xs) :
      Access (.branch t l r) k (xs ++ t.directRight)

def relaxed (g : Gene) (h : Host) : Set Score :=
  {s | ∃ k, Subhost h k ∧ ∃ a : At g k, a.score = s}

def displayed (g : Gene) (h : Host) : Set Score :=
  {s | ∃ θ, s ∈ relaxed g (h.prune θ)}

def Supports (g : Gene) (h : Host) (s : Score) (xs : List Literal) : Prop :=
  ∃ k ys, Access h k ys ∧ ∃ a : At g k, a.score = s ∧ xs = ys ++ a.requirements

def Dispute (xs : List Literal) (i : ℕ) : Prop := (i,true) ∈ xs ∧ (i,false) ∈ xs

def Ready (g : Gene) (h : Host) : Prop :=
  ∀ s ∈ pareto (relaxed g h), ∃ xs, Supports g h s xs ∧ ∀ i, ¬ Dispute xs i

def SplitAt (g : Gene) (h : Host) (i : ℕ) : Prop :=
  ∃ s ∈ pareto (relaxed g h), ∃ xs, Supports g h s xs ∧ Dispute xs i

/-- A trace records a choice of witness at each search node and its total call count. -/
inductive Search (g : Gene) : Host → Set Score → ℕ → Prop
  | stop {h} (p : Ready g h) : Search g h (pareto (relaxed g h)) 1
  | branch {h i a b x y} (p : SplitAt g h i)
      (u : Search g (h.assign i false) a x) (v : Search g (h.assign i true) b y) :
      Search g h (pareto (a ∪ b)) (x+y+1)

end WeightedLoss
