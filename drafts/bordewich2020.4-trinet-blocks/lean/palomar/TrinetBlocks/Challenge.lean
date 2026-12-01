module
public import Mathlib
public section
noncomputable section
namespace TrinetBlocks

mutual
  inductive Tree where
    | empty
    | tip (x : Nat)
    | fork (a b : Tree)
    | gall (bottom : Tree) (left right : Forest)
    deriving Repr, DecidableEq
  inductive Forest where
    | nil
    | cons (a : Tree) (rest : Forest)
    deriving Repr, DecidableEq
end

def Forest.items : Forest → List Tree
  | .nil => []
  | .cons a rest => a :: rest.items

def Forest.pack : List Tree → Forest := List.foldr Forest.cons .nil

def present (t : Tree) : List Tree := if t = .empty then [] else [t]

def smartFork (a b : Tree) : Tree :=
  if a = .empty then b else if b = .empty then a else .fork a b

def smartGall (b : Tree) (l r : Forest) : Tree :=
  match present b ++ l.items ++ r.items with
  | [] => .empty
  | [a] => a
  | _ => .gall b l r

def prepend (a : Tree) (rest : Forest) : Forest := if a = .empty then rest else .cons a rest

mutual
  def leaves : Tree → List Nat
    | .empty => []
    | .tip x => [x]
    | .fork a b => leaves a ++ leaves b
    | .gall b l r => leaves b ++ forestLeaves l ++ forestLeaves r
  def forestLeaves : Forest → List Nat
    | .nil => []
    | .cons a rest => leaves a ++ forestLeaves rest
end

def taxa (t : Tree) := (leaves t).toFinset

mutual
  def legal (ordinary : Bool) : Tree → Prop
    | .empty | .tip _ => True
    | .fork a b => a ≠ .empty ∧ b ≠ .empty ∧ legal ordinary a ∧ legal ordinary b
    | .gall b l r => (ordinary = true → b ≠ .empty) ∧
        2 ≤ (present b ++ l.items ++ r.items).length ∧ legal ordinary b ∧
        forestLegal ordinary l ∧ forestLegal ordinary r
  def forestLegal (ordinary : Bool) : Forest → Prop
    | .nil => True
    | .cons a rest => a ≠ .empty ∧ legal ordinary a ∧ forestLegal ordinary rest
end

def State (X : Finset Nat) (t : Tree) := legal false t ∧ (leaves t).Nodup ∧ taxa t = X
def Ordinary (X : Finset Nat) (t : Tree) := legal true t ∧ (leaves t).Nodup ∧ taxa t = X

mutual
  def trace (S : Finset Nat) : Tree → Tree
    | .empty => .empty
    | .tip x => if x ∈ S then .tip x else .empty
    | .fork a b => smartFork (trace S a) (trace S b)
    | .gall b l r => smartGall (trace S b) (traceF S l) (traceF S r)
  def traceF (S : Finset Nat) : Forest → Forest
    | .nil => .nil
    | .cons a rest => prepend (trace S a) (traceF S rest)
end

def catSide : Forest → Tree
  | .nil => .empty
  | .cons a rest => smartFork a (catSide rest)

def ordinaryGall (b : Tree) (l r : Forest) : Tree :=
  if b = .empty then smartFork (catSide l) (catSide r) else smartGall b l r

mutual
  def decode : Tree → Tree
    | .empty => .empty
    | .tip x => .tip x
    | .fork a b => smartFork (decode a) (decode b)
    | .gall b l r => ordinaryGall (decode b) (decodeF l) (decodeF r)
  def decodeF : Forest → Forest
    | .nil => .nil
    | .cons a rest => prepend (decode a) (decodeF rest)
end

-- Recursive evaluation of ordinary restrictions: vacant gall bottoms become caterpillars.
mutual
  def restrictOrd (S : Finset Nat) : Tree → Tree
    | .empty => .empty
    | .tip x => if x ∈ S then .tip x else .empty
    | .fork a b => smartFork (restrictOrd S a) (restrictOrd S b)
    | .gall b l r => ordinaryGall (restrictOrd S b) (restrictOrdF S l) (restrictOrdF S r)
  def restrictOrdF (S : Finset Nat) : Forest → Forest
    | .nil => .nil
    | .cons a rest => prepend (restrictOrd S a) (restrictOrdF S rest)
end

-- Forget fork flips and gall side exchanges while preserving every within-side order.
def sortedPair (m n : Nat) := Nat.pair (min m n) (max m n)
mutual
  def key : Tree → Nat
    | .empty => 0
    | .tip x => 1 + Nat.pair 0 x
    | .fork a b => 1 + Nat.pair 1 (sortedPair (key a) (key b))
    | .gall b l r => 1 + Nat.pair 2 (Nat.pair (key b) (sortedPair (keyF l) (keyF r)))
  def keyF : Forest → Nat
    | .nil => 0
    | .cons a rest => 1 + Nat.pair (key a) (keyF rest)
end

abbrev Addr := List Nat
abbrev Arc := Addr × Addr
structure DAG where
  root : Addr
  arcs : Finset Arc
  marks : Finset (Addr × Nat)
  deriving DecidableEq

def vertices (g : DAG) := insert g.root
  (g.arcs.image Prod.fst ∪ g.arcs.image Prod.snd ∪ g.marks.image Prod.fst)

def Iso (g h : DAG) : Prop := ∃ f : Addr → Addr,
  Set.BijOn f (vertices g : Set Addr) (vertices h : Set Addr) ∧
  f g.root = h.root ∧ g.arcs.image (fun e => (f e.1, f e.2)) = h.arcs ∧
  g.marks.image (fun e => (f e.1, e.2)) = h.marks

def combine (p : Addr) (arcs : Finset Arc) (parts : List DAG) : DAG :=
  ⟨p, parts.foldl (fun es g => es ∪ g.arcs) arcs,
   parts.foldl (fun ms g => ms ∪ g.marks) ∅⟩

mutual
  def expandAt : Tree → Addr → DAG
    | .empty, p => ⟨p, ∅, ∅⟩
    | .tip x, p => ⟨p, ∅, {(p,x)}⟩
    | .fork a b, p => combine p {(p,p++[0]),(p,p++[1])}
        [expandAt a (p++[0]), expandAt b (p++[1])]
    | .gall b l r, p => combine p {(p++[0],p++[1])}
        [expandAt b (p++[1]), expandSide l p p 2 0, expandSide r p p 3 0]
  def expandSide : Forest → Addr → Addr → Nat → Nat → DAG
    | .nil, base, prev, _, _ => ⟨prev, {(prev,base++[0])}, ∅⟩
    | .cons a rest, base, prev, side, i =>
      let v := base ++ [side,i]
      combine prev {(prev,v),(v,v++[0])}
        [expandAt a (v++[0]), expandSide rest base v side (i+1)]
end

def expand (t : Tree) := expandAt t []

def consecutive : List Addr → List Arc
  | [] | [_] => []
  | a :: b :: rest => (a,b) :: consecutive (b :: rest)

def Path (g : DAG) (s t : Addr) (p : List Addr) : Prop :=
  p.head? = some s ∧ p.getLast? = some t ∧ ∀ e ∈ consecutive p, e ∈ g.arcs

def Reach (g : DAG) (s t : Addr) := ∃ p, Path g s t p

def Stable (g : DAG) (Y : Finset Nat) (s : Addr) := ∀ v x, (v,x) ∈ g.marks → x ∈ Y →
  ∀ p, Path g g.root v p → s ∈ p

def Lowest (g : DAG) (Y : Finset Nat) (s : Addr) := Stable g Y s ∧
  ∀ v, Stable g Y v → Reach g v s

noncomputable def trimmed (g : DAG) (Y : Finset Nat) (s : Addr) : DAG := by
  classical
  exact ⟨s,g.arcs.filter (fun e => Reach g s e.1 ∧
    ∃ v x, (v,x) ∈ g.marks ∧ x ∈ Y ∧ Reach g e.2 v), g.marks.filter (fun m => m.2 ∈ Y)⟩

def Contract (g h : DAG) := ∃ v p q, v ≠ g.root ∧ (p,v) ∈ g.arcs ∧ (v,q) ∈ g.arcs ∧
  (∀ a, (a,v) ∈ g.arcs → a = p) ∧ (∀ b, (v,b) ∈ g.arcs → b = q) ∧
  h = ⟨g.root,insert (p,q) ((g.arcs.erase (p,v)).erase (v,q)), g.marks⟩

def CleanRestriction (g : DAG) (Y : Finset Nat) (h : DAG) := ∃ s k,
  Lowest g Y s ∧ Relation.ReflTransGen Contract (trimmed g Y s) k ∧
  (∀ j, ¬ Contract k j) ∧ Iso k h

-- Vertex-disjoint split/rejoin cycles as in the source.
def Cycle (g : DAG) (E : Finset Arc) := ∃ s t p q, s ≠ t ∧ p ≠ q ∧
  Path g s t p ∧ Path g s t q ∧ p.Nodup ∧ q.Nodup ∧
  p.toFinset ∩ q.toFinset = {s,t} ∧ E = (consecutive p ++ consecutive q).toFinset

def LevelOne (g : DAG) (X : Finset Nat) : Prop :=
  (∀ e ∈ g.arcs, ¬ Reach g e.2 e.1) ∧ (∀ v ∈ vertices g, Reach g g.root v) ∧
  (∀ v ∈ vertices g, let i := (g.arcs.filter (fun e => e.2 = v)).card
                      let o := (g.arcs.filter (fun e => e.1 = v)).card
                      if v = g.root then i = 0 ∧ (o = 2 ∨ o = 0)
                      else (i = 1 ∧ (o = 0 ∨ o = 2)) ∨ (i = 2 ∧ o = 1)) ∧
  (∀ v ∈ vertices g, (¬ ∃ q, (v,q) ∈ g.arcs) ↔ ∃! x, (v,x) ∈ g.marks) ∧
  (∀ m ∈ g.marks, ¬ ∃ q, (m.1,q) ∈ g.arcs) ∧
  (∀ x ∈ X, ∃! v, (v,x) ∈ g.marks) ∧ g.marks.image Prod.snd = X ∧
  (∀ E F, Cycle g E → Cycle g F → E ≠ F →
    Disjoint (E.image Prod.fst ∪ E.image Prod.snd) (F.image Prod.fst ∪ F.image Prod.snd))

structure Constraint where
  scope : Finset Nat
  target : Tree
  weight : Nat

def reward (c : Constraint) (n : Tree) :=
  if key (restrictOrd c.scope n) = key c.target then c.weight else 0

def score (cs : List Constraint) (n : Tree) := (cs.map (fun c => reward c n)).sum

-- A bag tree carries its assigned constraints. Its parent-first running intersection
-- is expressed locally by the boundary of each child and the preceding siblings.
mutual
  inductive Bags where
    | node (bag : Finset Nat) (cs : List Constraint) (children : Branches)
  inductive Branches where
    | nil
    | cons (t : Bags) (rest : Branches)
end

mutual
  def allTaxa : Bags → Finset Nat
    | .node b _ f => b ∪ allTaxaF f
  def allTaxaF : Branches → Finset Nat
    | .nil => ∅
    | .cons t f => allTaxa t ∪ allTaxaF f
end
mutual
  def allConstraints : Bags → List Constraint
    | .node _ cs f => cs ++ allConstraintsF f
  def allConstraintsF : Branches → List Constraint
    | .nil => []
    | .cons t f => allConstraints t ++ allConstraintsF f
end

def rootBag : Bags → Finset Nat | .node b _ _ => b

mutual
  def Valid : Bags → Prop
    | .node b cs f => (∀ c ∈ cs, c.scope.Nonempty ∧ c.scope ⊆ b ∧ Ordinary c.scope c.target) ∧
        ValidChildren b b f
  def ValidChildren (parent seen : Finset Nat) : Branches → Prop
    | .nil => True
    | .cons t f => Valid t ∧ (allTaxa t ∩ seen ⊆ parent ∩ rootBag t) ∧
        ValidChildren parent (seen ∪ allTaxa t) f
end

-- sSup of a set of natural scores; the nonempty finite-state maximum is attained.
mutual
  noncomputable def value : Bags → Tree → Nat
    | .node _ cs f, p => score cs (decode p) + valueF f p
  noncomputable def valueF : Branches → Tree → Nat
    | .nil, _ => 0
    | .cons t f, p => sSup {v : Nat | ∃ q, State (rootBag t) q ∧
        trace (taxa p ∩ rootBag t) q = trace (taxa p ∩ rootBag t) p ∧ v = value t q} + valueF f p
end

noncomputable def optimum (t : Bags) := sSup {v : Nat | ∃ p, State (rootBag t) p ∧ v = value t p}

def stateBound (b : Nat) := 24^(2*b) * Nat.factorial b

def comparisonsBound (b edges : Nat) := edges * stateBound b ^ 2

def attachment (a b bottom : Nat) : Tree :=
  .gall (.tip bottom) .nil (.cons (.tip a) (.cons (.tip b) .nil))

-- Incidence bags use Sum.inl for taxon vertices and Sum.inr for constraint IDs.
def toPrimal (scopes : Nat → Finset Nat) (bag : Finset (Nat ⊕ Nat)) :=
  bag.biUnion (Sum.elim (fun x => {x}) scopes)

-- On a rooted parent-first bag tree, a label seen earlier and in the current bag
-- must occur in its parent bag. This is the running-intersection axiom.
def Running {α : Type} [DecidableEq α] {k : Nat} (parent : Fin k → Fin k)
    (bag : Fin k → Finset α) := ∀ i j, j.val < i.val → bag i ∩ bag j ⊆ bag (parent i)

end TrinetBlocks

namespace TrinetBlocksChallenge
open TrinetBlocks

theorem trace_state {X : Finset Nat} {d : Tree} (hd : State X d) (Y : Finset Nat) :
    State (X ∩ Y) (trace Y d) := by
  sorry

theorem trace_comp (d : Tree) (A B : Finset Nat) :
    trace B (trace A d) = trace (A ∩ B) d := by
  sorry

theorem decode_ordinary {X : Finset Nat} {d : Tree} (hd : State X d) : Ordinary X (decode d) := by
  sorry

theorem ordinary_code {X : Finset Nat} {n : Tree} (hn : Ordinary X n) :
    State X n ∧ decode n = n := by
  sorry

theorem level_one_grammar (g : DAG) (X : Finset Nat) (hx : X.Nonempty) :
    LevelOne g X ↔ ∃ n, Ordinary X n ∧ Iso (expand n) g := by
  sorry

theorem network_key {X : Finset Nat} {m n : Tree} (hm : Ordinary X m) (hn : Ordinary X n) :
    key m = key n ↔ Iso (expand m) (expand n) := by
  sorry

theorem graph_restriction {X Y : Finset Nat} {n : Tree} (hn : Ordinary X n)
    (hy : Y.Nonempty) (hsub : Y ⊆ X) :
    CleanRestriction (expand n) Y (expand (restrictOrd Y n)) := by
  sorry

theorem decode_trace {X : Finset Nat} {d : Tree} (hd : State X d) (Y : Finset Nat) :
    decode (trace Y d) = restrictOrd Y (decode d) := by
  sorry

theorem decoded_graph_trace {X Y : Finset Nat} {d : Tree} (hd : State X d)
    (hy : Y.Nonempty) (hsub : Y ⊆ X) :
    CleanRestriction (expand (decode d)) Y (expand (decode (trace Y d))) := by
  sorry

theorem amalgamate_exists {X Y : Finset Nat} {p q : Tree} (hp : State X p) (hq : State Y q)
    (hs : trace (X ∩ Y) p = trace (X ∩ Y) q) :
    ∃ d, State (X ∪ Y) d ∧ trace X d = p ∧ trace Y d = q := by
  sorry

theorem amalgamate_iff {X Y : Finset Nat} {p q : Tree} (hp : State X p) (hq : State Y q) :
    (∃ d, State (X ∪ Y) d ∧ trace X d = p ∧ trace Y d = q) ↔
      trace (X ∩ Y) p = trace (X ∩ Y) q := by
  sorry

theorem shared_binet : key (restrictOrd {0,1} (attachment 0 1 2)) =
    key (restrictOrd {0,1} (attachment 1 0 3)) := by
  sorry

theorem opposite_orders : ¬ ∃ n, Ordinary {0,1,2,3} n ∧
    key (restrictOrd {0,1,2} n) = key (attachment 0 1 2) ∧
    key (restrictOrd {0,1,3} n) = key (attachment 1 0 3) := by
  sorry

theorem bag_optimum (t : Bags) (ht : Valid t) {p : Tree} (hp : State (rootBag t) p) :
    (∃ d, State (allTaxa t) d ∧ trace (rootBag t) d = p ∧
      score (allConstraints t) (decode d) = value t p) ∧
    (∀ d, State (allTaxa t) d → trace (rootBag t) d = p →
      score (allConstraints t) (decode d) ≤ value t p) := by
  sorry

theorem state_count (X : Finset Nat) : ∃ states : Finset Tree,
    (∀ d, d ∈ states ↔ State X d) ∧ states.card ≤ stateBound X.card := by
  sorry

theorem weighted_witness (t : Bags) (ht : Valid t) :
    ∃ n, Ordinary (allTaxa t) n ∧ score (allConstraints t) n = optimum t ∧
      ∀ m, Ordinary (allTaxa t) m → score (allConstraints t) m ≤ optimum t := by
  sorry

theorem edge_comparisons (b : Nat) (sizes : List (Nat × Nat))
    (h : ∀ e ∈ sizes, e.1 ≤ stateBound b ∧ e.2 ≤ stateBound b) :
    (sizes.map (fun e => e.1 * e.2)).sum ≤ comparisonsBound b sizes.length := by
  sorry

theorem incidence_bag_size (scopes : Nat → Finset Nat) (bag : Finset (Nat ⊕ Nat)) (r : Nat)
    (h : ∀ i, Sum.inr i ∈ bag → (scopes i).card ≤ r) :
    (toPrimal scopes bag).card ≤ max 1 r * bag.card := by
  sorry

theorem incidence_decomposition {k : Nat} (parent : Fin k → Fin k)
    (earlier : ∀ i, 0 < i.val → (parent i).val < i.val)
    (bag : Fin k → Finset (Nat ⊕ Nat)) (scopes : Nat → Finset Nat)
    (hr : Running parent bag)
    (edge : ∀ j i x, Sum.inr i ∈ bag j → x ∈ scopes i →
      ∃ t, Sum.inr i ∈ bag t ∧ Sum.inl x ∈ bag t) :
    Running parent (fun t => toPrimal scopes (bag t)) ∧
    ∀ j i, Sum.inr i ∈ bag j → scopes i ⊆ toPrimal scopes (bag j) := by
  sorry

theorem state_growth (b : Nat) : stateBound b ≤ (576 * (b+1))^b := by
  sorry

theorem feasible_iff (t : Bags) (ht : Valid t)
    (hpos : ∀ c ∈ allConstraints t, 0 < c.weight) :
    (∃ n, Ordinary (allTaxa t) n ∧ ∀ c ∈ allConstraints t,
      key (restrictOrd c.scope n) = key c.target) ↔
    optimum t = ((allConstraints t).map Constraint.weight).sum := by
  sorry

end TrinetBlocksChallenge
