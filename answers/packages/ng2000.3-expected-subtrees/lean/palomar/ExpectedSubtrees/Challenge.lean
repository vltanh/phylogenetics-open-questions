module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring.Basic
public import Init.Data.List.Pairwise
public import Init.Data.List.FinRange

@[expose] public section

set_option autoImplicit false

-- BEGIN SHARED DEFINITIONS

namespace ExpectedSubtrees
section
noncomputable section
attribute [local instance] Classical.propDecidable

inductive BTree (α : Type) where
  | leaf (label : α)
  | fork (left right : BTree α)
  deriving Repr, DecidableEq

end
end
end ExpectedSubtrees

namespace ExpectedSubtrees.BTree
section
variable {α : Type}
noncomputable section
attribute [local instance] Classical.propDecidable

def Mem (a : α) : BTree α → Prop
  | .leaf b => a = b
  | .fork l r => l.Mem a ∨ r.Mem a

def Unique : BTree α → Prop
  | .leaf _ => True
  | .fork l r => l.Unique ∧ r.Unique ∧ ∀ a, l.Mem a → ¬ r.Mem a

def leafCount : BTree α → Nat
  | .leaf _ => 1
  | .fork l r => l.leafCount + r.leafCount

def Clade (a b c : α) : BTree α → Prop
  | .leaf v => a = v ∧ b = v ∧ c ≠ v
  | .fork l r =>
      ((l.Mem a ∨ r.Mem a) ∧ (l.Mem b ∨ r.Mem b) ∧
        ¬ (l.Mem c ∨ r.Mem c)) ∨ l.Clade a b c ∨ r.Clade a b c

def Trip (T : BTree α) (a b c : α) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ T.Mem a ∧ T.Mem b ∧ T.Mem c ∧ T.Clade a b c

def Displays (T : BTree α) : BTree α → Prop
  | .leaf a => T.Mem a
  | .fork l r =>
      T.Displays l ∧ T.Displays r ∧
      (∀ a b c, l.Mem a → l.Mem b → r.Mem c → a ≠ b → T.Trip a b c) ∧
      (∀ a b c, r.Mem a → r.Mem b → l.Mem c → a ≠ b → T.Trip a b c)

end
end
end ExpectedSubtrees.BTree

namespace ExpectedSubtrees
section
noncomputable section
attribute [local instance] Classical.propDecidable

abbrev Label (n : Nat) := Option (Fin n × Fin 3)

def lab {n : Nat} (i : Fin n) (p : Fin 3) : Label n := some (i,p)

def trueTree {n : Nat} (i : Fin n) : BTree (Label n) :=
  .fork (.fork (.leaf (lab i 0)) (.leaf (lab i 1))) (.leaf (lab i 2))

def falseTree {n : Nat} (i : Fin n) : BTree (Label n) :=
  .fork (.leaf (lab i 0)) (.fork (.leaf (lab i 1)) (.leaf (lab i 2)))

def block {n : Nat} (bits : Fin n → Bool) (i : Fin n) : BTree (Label n) :=
  if bits i then trueTree i else falseTree i

def pairTree {n : Nat} (i j : Fin n) : BTree (Label n) :=
  .fork (trueTree i) (trueTree j)

def truth {n : Nat} (T : BTree (Label n)) (i : Fin n) : Prop :=
  T.Trip (lab i 0) (lab i 1) (lab i 2)

def Separated {n : Nat} (T : BTree (Label n)) : Prop :=
  ∀ i j : Fin n, i ≠ j → ∀ p q r : Fin 3, p ≠ q →
    T.Trip (lab i p) (lab i q) (lab j r)

def assemble {n : Nat} (bits : Fin n → Bool) : List (Fin n) → BTree (Label n)
  | [] => .leaf none
  | i :: is => .fork (block bits i) (assemble bits is)

def canonical {n : Nat} (bits : Fin n → Bool) : BTree (Label n) :=
  assemble bits (List.finRange n)

end
end
end ExpectedSubtrees

namespace ExpectedSubtrees.BTree
section
variable {α : Type}
noncomputable section
attribute [local instance] Classical.propDecidable

def pruneJoin : Option (BTree α) → Option (BTree α) → Option (BTree α)
  | none, r => r
  | l, none => l
  | some l, some r => some (.fork l r)

def prune (keep : α → Bool) : BTree α → Option (BTree α)
  | .leaf a => if keep a then some (.leaf a) else none
  | .fork l r => pruneJoin (prune keep l) (prune keep r)

def OptionMem (a : α) : Option (BTree α) → Prop
  | none => False
  | some t => t.Mem a

def OptionClade (a b c : α) : Option (BTree α) → Prop
  | none => False
  | some t => t.Clade a b c

def OptionTrip (a b c : α) : Option (BTree α) → Prop
  | none => False
  | some t => t.Trip a b c

inductive Same : BTree α → BTree α → Prop where
  | leaf (a : α) : Same (.leaf a) (.leaf a)
  | fork {l r l' r'} : Same l l' → Same r r' → Same (.fork l r) (.fork l' r')
  | swap {l r l' r'} : Same l r' → Same r l' → Same (.fork l r) (.fork l' r')

def keeps [DecidableEq α] : BTree α → α → Bool
  | .leaf b, a => decide (a = b)
  | .fork l r, a => keeps l a || keeps r a

def Restricts [DecidableEq α] (T S : BTree α) : Prop :=
  ∃ U, prune (keeps S) T = some U ∧ Same U S

end
end
end ExpectedSubtrees.BTree

namespace ExpectedSubtrees
section
variable {K Ω : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
noncomputable section
attribute [local instance] Classical.propDecidable

abbrev Atoms (K Ω : Type) := List (K × Ω)

def mass (xs : Atoms K Ω) (P : Ω → Prop) : K :=
  match xs with
  | [] => 0
  | (w, x) :: rest => (if P x then w else 0) + mass rest P

def Nonnegative (xs : Atoms K Ω) : Prop := ∀ a ∈ xs, 0 ≤ a.1

def Probability (xs : Atoms K Ω) : Prop := Nonnegative xs ∧ mass xs (fun _ => True) = 1

def AlmostSure (xs : Atoms K Ω) (P : Ω → Prop) : Prop :=
  ∀ a ∈ xs, 0 < a.1 → P a.2

def mapAtoms {Ξ : Type} (f : Ω → Ξ) (xs : Atoms K Ω) : Atoms K Ξ :=
  xs.map (fun a => (a.1, f a.2))

end
end
end ExpectedSubtrees

namespace ExpectedSubtrees
section
variable {K Ω V : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
noncomputable section
attribute [local instance] Classical.propDecidable

def ThreeColorable (E : V → V → Prop) : Prop :=
  ∃ color : V → Fin 3, ∀ u v, E u v → color u ≠ color v

def beta (a : K) : K := a + (1 - a) / 3

def GateMarginals (xs : Atoms K Ω) (E : V → V → Prop) (a : K)
    (G : Ω → Prop) (X : Ω → V → Fin 3 → Prop) : Prop :=
  mass xs G = a ∧
  (∀ v c, mass xs (fun x => X x v c) = beta a) ∧
  (∀ v c, mass xs (fun x => G x ∧ X x v c) = a) ∧
  (∀ v c d, c ≠ d → mass xs (fun x => X x v c ∧ X x v d) = a) ∧
  (∀ u v, E u v → ∀ c, mass xs (fun x => X x u c ∧ X x v c) = a)

def gateState (r : Fin 4) : Prop := r = 0

def fourAtoms (a : K) : Atoms K (Fin 4) :=
  [(a,⟨0,by decide⟩),((1-a)/3,⟨1,by decide⟩),((1-a)/3,⟨2,by decide⟩),((1-a)/3,⟨3,by decide⟩)]

def witnessState (color : V → Fin 3) (r : Fin 4) (v : V) (c : Fin 3) : Prop :=
  r = 0 ∨ c.val = ((color v).val + r.val - 1) % 3

end
end
end ExpectedSubtrees

namespace ExpectedSubtrees
section
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
noncomputable section
attribute [local instance] Classical.propDecidable

abbrev TargetTree (n : Nat) := BTree (Label (3*n+1))

def gateIndex (n : Nat) : Fin (3*n+1) := ⟨0,Nat.zero_lt_succ _⟩

def variableIndex {n : Nat} (v : Fin n) (c : Fin 3) : Fin (3*n+1) :=
  ⟨3*v.val+c.val+1,Nat.succ_lt_succ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left c.isLt _)
    ((Nat.mul_succ 3 v.val).symm.le.trans (Nat.mul_le_mul_left _ v.isLt)))⟩

def sepTree {m : Nat} (i j : Fin m) (p q r : Fin 3) : BTree (Label m) :=
  .fork (.fork (.leaf (lab i p)) (.leaf (lab i q))) (.leaf (lab j r))

def anchorTree (n : Nat) : TargetTree n :=
  .fork (.fork (.leaf (lab (gateIndex n) 0)) (.leaf (lab (gateIndex n) 1))) (.leaf none)

inductive Query {n : Nat} (E : Fin n → Fin n → Prop) (a : K) : TargetTree n → K → Prop where
  | separation (i j : Fin (3*n+1)) (hij : i ≠ j) (p q r : Fin 3) (hpq : p ≠ q) :
      Query E a (sepTree i j p q r) 1
  | anchor : Query E a (anchorTree n) 1
  | gate : Query E a (trueTree (gateIndex n)) a
  | single (v : Fin n) (c : Fin 3) : Query E a (trueTree (variableIndex v c)) (beta a)
  | gatePair (v : Fin n) (c : Fin 3) :
      Query E a (pairTree (gateIndex n) (variableIndex v c)) a
  | vertexPair (v : Fin n) (c d : Fin 3) (hcd : c ≠ d) :
      Query E a (pairTree (variableIndex v c) (variableIndex v d)) a
  | edgePair (u v : Fin n) (huv : E u v) (c : Fin 3) :
      Query E a (pairTree (variableIndex u c) (variableIndex v c)) a

def ValidTree {n : Nat} (T : TargetTree n) : Prop :=
  T.Unique ∧ ∀ x : Label (3*n+1), T.Mem x

def IsLift {n : Nat} (E : Fin n → Fin n → Prop) (a : K)
    (xs : Atoms K (TargetTree n)) : Prop :=
  Probability xs ∧
  (∀ z ∈ xs, ValidTree z.2) ∧
  ∀ q p, Query E a q p → mass xs (fun T => T.Displays q) = p

def ExpectedFeasible {n : Nat} (E : Fin n → Fin n → Prop) (a : K) : Prop :=
  ∃ xs : Atoms K (TargetTree n), IsLift E a xs

def witnessBits {n : Nat} (color : Fin n → Fin 3) (r : Fin 4)
    (i : Fin (3*n+1)) : Bool :=
  if hi : i.val = 0 then decide (gateState r)
  else
    let v : Fin n := ⟨(i.val-1)/3,Nat.div_lt_of_lt_mul
      (Nat.sub_one_lt_of_le (Nat.pos_of_ne_zero hi) (Nat.le_of_lt_succ i.isLt))⟩
    let c : Fin 3 := ⟨(i.val-1)%3,Nat.mod_lt _ (by decide)⟩
    decide (witnessState color r v c)

def witnessTree {n : Nat} (color : Fin n → Fin 3) (r : Fin 4) : TargetTree n :=
  canonical (witnessBits color r)

def witnessLaw {n : Nat} (a : K) (color : Fin n → Fin 3) : Atoms K (TargetTree n) :=
  mapAtoms (witnessTree color) (fourAtoms a)

end
end
end ExpectedSubtrees

namespace ExpectedSubtrees
section
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
noncomputable section
attribute [local instance] Classical.propDecidable

abbrev Record (n : Nat) (K : Type) := TargetTree n × K

def sepRecords (n : Nat) : List (Record n K) :=
  (List.finRange (3*n+1)).flatMap fun i =>
    ((List.finRange (3*n+1)).filter fun j => decide (i ≠ j)).flatMap fun j =>
      (List.finRange 3).flatMap fun p =>
        ((List.finRange 3).filter fun q => decide (p ≠ q)).flatMap fun q =>
          (List.finRange 3).map fun r => (sepTree i j p q r, 1)

def singleRecords (n : Nat) (a : K) : List (Record n K) :=
  (List.finRange n).flatMap fun v =>
    (List.finRange 3).map fun c => (trueTree (variableIndex v c),beta a)

def gateRecords (n : Nat) (a : K) : List (Record n K) :=
  (List.finRange n).flatMap fun v =>
    (List.finRange 3).map fun c => (pairTree (gateIndex n) (variableIndex v c),a)

def vertexRecords (n : Nat) (a : K) : List (Record n K) :=
  (List.finRange n).flatMap fun v =>
    (List.finRange 3).flatMap fun c =>
      ((List.finRange 3).filter fun d => decide (c ≠ d)).map fun d =>
        (pairTree (variableIndex v c) (variableIndex v d),a)

def edgeRecords {n : Nat} (E : Fin n → Fin n → Prop) (a : K) : List (Record n K) :=
  (List.finRange n).flatMap fun u =>
    ((List.finRange n).filter fun v => decide (E u v)).flatMap fun v =>
      (List.finRange 3).map fun c => (pairTree (variableIndex u c) (variableIndex v c),a)

def inputList {n : Nat} (E : Fin n → Fin n → Prop) (a : K) : List (Record n K) :=
  sepRecords n ++ [(anchorTree n,1),(trueTree (gateIndex n),a)] ++ singleRecords n a ++
    gateRecords n a ++ vertexRecords n a ++ edgeRecords E a

def ListFeasible {n : Nat} (qs : List (Record n K)) : Prop :=
  ∃ xs : Atoms K (TargetTree n), Probability xs ∧
    (∀ z ∈ xs, ValidTree z.2) ∧
    ∀ r ∈ qs, mass xs (fun T => T.Displays r.1) = r.2

end
end
end ExpectedSubtrees

namespace ExpectedSubtrees
section
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
noncomputable section
attribute [local instance] Classical.propDecidable

def allTrueTree (n : Nat) : TargetTree n := canonical (fun _ => true)

end
end
end ExpectedSubtrees

namespace ExpectedSubtrees

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def guarded {m : Nat} (i : Fin m) (x : Label m) : BTree (Label m) :=
  .fork (trueTree i) (.leaf x)

inductive InteriorQuery {n : Nat} (E : Fin n → Fin n → Prop) (a : K) :
    TargetTree n → K → Prop where
  | keep (q p) (h : Query E a q p) (hp : p ≠ 1) : InteriorQuery E a q p
  | guard (i : Fin (3*n+1)) (p : K) (x : Label (3*n+1))
      (h : Query E a (trueTree i) p) (hp : p ≠ 1) (hx : ¬ (trueTree i).Mem x) :
      InteriorQuery E a (guarded i x) p

def InteriorLift {n : Nat} (E : Fin n → Fin n → Prop) (a : K)
    (xs : Atoms K (TargetTree n)) : Prop :=
  Probability xs ∧ (∀ z ∈ xs, ValidTree z.2) ∧
    ∀ q p, InteriorQuery E a q p → mass xs (fun T => T.Displays q) = p

end ExpectedSubtrees

-- END SHARED DEFINITIONS


open ExpectedSubtrees
namespace ExpectedSubtreesChallenge
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem main_reduction {n : Nat} (E : Fin n → Fin n → Prop)
    (hloop : ∀ v, ¬ E v v) (a : K) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    ListFeasible (inputList E a) ↔ ThreeColorable E := by
  sorry

theorem literal_restriction {α : Type} [DecidableEq α] (T S : BTree α)
    (hT : T.Unique) (hS : S.Unique) : T.Displays S ↔ T.Restricts S := by
  sorry

theorem conjunction {m : Nat} (T : BTree (Label m)) (hsep : Separated T)
    (i j : Fin m) (hij : i ≠ j) :
    T.Displays (pairTree i j) ↔ truth T i ∧ truth T j := by
  sorry

theorem boolean_extraction {Ω V : Type} (xs : Atoms K Ω) (hp : Probability xs)
    (E : V → V → Prop) (a : K) (ha : a < 1) (G : Ω → Prop)
    (X : Ω → V → Fin 3 → Prop) (hm : GateMarginals xs E a G X) : ThreeColorable E := by
  sorry

theorem four_outcomes {V : Type} (E : V → V → Prop) (a : K)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (color : V → Fin 3)
    (hc : ∀ u v, E u v → color u ≠ color v) :
    Probability (fourAtoms a) ∧ GateMarginals (fourAtoms a) E a gateState (witnessState color) := by
  sorry

theorem confidence_values {n : Nat} (E : Fin n → Fin n → Prop) (a c : K)
    (hca : c ≤ a) (ha : a ≤ 1) (q : TargetTree n) (p : K) (hq : Query E a q p) :
    (c ≤ p ∧ p ≤ 1) ∧ (p = a ∨ p = beta a ∨ p = 1) := by
  sorry

theorem input_promises {n : Nat} (E : Fin n → Fin n → Prop) (hloop : ∀ v, ¬ E v v)
    (a : K) (q : TargetTree n) (p : K) (hq : Query E a q p) :
    q.Unique ∧ (q.leafCount = 3 ∨ q.leafCount = 6) ∧ (allTrueTree n).Displays q := by
  sorry

theorem active_taxa {n : Nat} (E : Fin n → Fin n → Prop) (a : K)
    (x : Label (3*n+1)) : ∃ q p, Query E a q p ∧ q.Mem x := by
  sorry

theorem four_tree_certificate {n : Nat} (E : Fin n → Fin n → Prop)
    (hloop : ∀ v, ¬ E v v) (a : K) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    ExpectedFeasible E a ↔ ∃ color : Fin n → Fin 3,
      IsLift E a (witnessLaw a color) ∧ (witnessLaw a color).length = 4 := by
  sorry

theorem tree_size {n : Nat} (color : Fin n → Fin 3) (r : Fin 4) :
    (witnessTree color r).leafCount = 9*n+4 := by
  sorry

theorem input_size {n : Nat} (E : Fin n → Fin n → Prop) (a : K) :
    (inputList E a).length ≤ 27*(3*n+1)*(3*n+1) + 15*n + 3*n*n + 2 := by
  sorry

theorem unordered_probabilities {n : Nat} (E : Fin n → Fin n → Prop) (a : K)
    (q s : TargetTree n) (p r : K) (hp : Query E a q p) (hr : Query E a s r)
    (he : BTree.Same q s) : p = r :=
  by
  sorry

theorem canonical_guard {m : Nat} (bits : Fin m → Bool) (i : Fin m) (x : Label m)
    (hx : ¬ (trueTree i).Mem x) :
    (canonical bits).Displays (guarded i x) ↔ (canonical bits).Displays (trueTree i) := by
  sorry

theorem interior_guard {n : Nat} (E : Fin n → Fin n → Prop) (a : K)
    (xs : Atoms K (TargetTree n)) (hl : InteriorLift E a xs)
    (i : Fin (3*n+1)) (p : K) (h : Query E a (trueTree i) p) (hp : p ≠ 1)
    (x : Label (3*n+1)) (hx : ¬ (trueTree i).Mem x) :
    AlmostSure xs (fun T => T.Displays (trueTree i) → T.Displays (guarded i x)) := by
  sorry

theorem interior_pair_mass {n : Nat} (E : Fin n → Fin n → Prop) (a : K)
    (xs : Atoms K (TargetTree n)) (hl : InteriorLift E a xs)
    (i j : Fin (3*n+1)) (hij : i ≠ j)
    (p q : K) (hi : Query E a (trueTree i) p) (hj : Query E a (trueTree j) q)
    (hp : p ≠ 1) (hq : q ≠ 1) :
    mass xs (fun T => truth T i ∧ truth T j) =
      mass xs (fun T => T.Displays (pairTree i j)) := by
  sorry

theorem interior_reduction {n : Nat} (E : Fin n → Fin n → Prop)
    (hloop : ∀ v, ¬ E v v) (a : K) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    (∃ xs : Atoms K (TargetTree n), InteriorLift E a xs) ↔ ThreeColorable E := by
  sorry

theorem interior_promises {n : Nat} (E : Fin n → Fin n → Prop)
    (hloop : ∀ v, ¬ E v v) (a : K) (ha1 : a < 1)
    (q : TargetTree n) (p : K) (hq : InteriorQuery E a q p) :
    a ≤ p ∧ p < 1 ∧ (p = a ∨ p = beta a) ∧ q.Unique ∧
    (q.leafCount = 3 ∨ q.leafCount = 4 ∨ q.leafCount = 6) ∧ (allTrueTree n).Displays q := by
  sorry

theorem interior_active {n : Nat} (E : Fin n → Fin n → Prop) (a : K) (ha : a < 1)
    (x : Label (3*n+1)) : ∃ q p, InteriorQuery E a q p ∧ q.Mem x := by
  sorry

theorem interior_unordered {K : Type} [Field K] [LinearOrder K] {n : Nat} (E : Fin n → Fin n → Prop) (a : K)
    (q s : TargetTree n) (p r : K) (hp : InteriorQuery E a q p) (hr : InteriorQuery E a s r)
    (he : BTree.Same q s) : p = r := by
  sorry

end ExpectedSubtreesChallenge
