import Mathlib

/-! Explicit metric displayed-tree contraction for the rare-route ladder.
Lengths are positive integer multiples of a common coalescent length.
The quotient removes only the arbitrary order of the two children. -/

namespace RareRoute

inductive MTree where
  | leaf : ℕ → MTree
  | node : ℕ → MTree → ℕ → MTree → MTree
  deriving DecidableEq

namespace MTree

inductive Same : MTree → MTree → Prop where
  | refl (t) : Same t t
  | symm {s t} : Same s t → Same t s
  | trans {s t u} : Same s t → Same t u → Same s u
  | node (a b : ℕ) {s s' t t'} :
      Same s s' → Same t t' → Same (node a s b t) (node a s' b t')
  | swap (a b : ℕ) (s t) : Same (node a s b t) (node b t a s)

instance treeSetoid : Setoid MTree where
  r := Same
  iseqv := ⟨Same.refl, Same.symm, Same.trans⟩

def Display := Quotient treeSetoid

def display (t : MTree) : Display := Quotient.mk' t

def specialLabel (second : Bool) : ℕ := if second then 1 else 0
def otherLabel (second : Bool) : ℕ := if second then 0 else 1

def cherryBase (second : Bool) : MTree :=
  node 2 (leaf (specialLabel second)) 2 (leaf (otherLabel second))

/-- The source number is 0 for A, 1 for C, and i+1 for S_i. -/
def base (second : Bool) (k source : ℕ) : MTree :=
  if source = 0 then
    node 1
      (node 1 (node 1 (leaf (specialLabel second)) (k+2) (leaf 3))
        2 (leaf (otherLabel second)))
      2 (leaf 2)
  else if source = 1 then
    node 1 (cherryBase second) 1 (node 1 (leaf 2) (k+2) (leaf 3))
  else
    node 1 (cherryBase second) 2 (leaf 2)

/-- Add the first j side taxa above the base. The selected source receives x;
all unselected side paths contract to an edge of length 2. -/
def grow (k source : ℕ) : ℕ → MTree → MTree
  | 0, t => t
  | j+1, t =>
      node 1 (grow k source j t)
        (if source = j+2 then 1 else 2)
        (if source = j+2 then
          node 1 (leaf (j+4)) (k+1-j) (leaf 3)
        else leaf (j+4))

def emittedRaw (second : Bool) (k source : ℕ) : MTree :=
  grow k source k (base second k source)

def emitted (second : Bool) (k source : ℕ) : Display :=
  display (emittedRaw second k source)

theorem cherryBase_same : Same (cherryBase false) (cherryBase true) := by
  exact Same.swap 2 2 (leaf 0) (leaf 1)

theorem base_common (k source : ℕ) (h : source ≠ 0) :
    Same (base false k source) (base true k source) := by
  unfold base
  simp only [h, ↓reduceIte]
  split_ifs
  · exact Same.node 1 1 cherryBase_same (Same.refl _)
  · exact Same.node 1 2 cherryBase_same (Same.refl _)

theorem grow_same (k source j : ℕ) {s t : MTree} (h : Same s t) :
    Same (grow k source j s) (grow k source j t) := by
  induction j with
  | zero => exact h
  | succ j ih =>
      exact Same.node 1 _ ih (Same.refl _)

theorem emitted_common (k source : ℕ) (h : source ≠ 0) :
    emitted false k source = emitted true k source := by
  apply Quotient.sound
  exact grow_same k source k (base_common k source h)

/-- Leaf labels are 0=a, 1=b, 2=c, 3=x, and j+3=z_j. -/
def leafLabel : MTree → Option ℕ
  | leaf a => some a
  | node _ _ _ _ => none

def topPair (s t : MTree) : Finset (Finset ℕ) :=
  match leafLabel s, leafLabel t with
  | some a, some b => {{a,b}}
  | _, _ => ∅

def cherries : MTree → Finset (Finset ℕ)
  | leaf _ => ∅
  | node _ s _ t => cherries s ∪ cherries t ∪ topPair s t

theorem same_leafLabel {s t : MTree} (h : Same s t) : leafLabel s = leafLabel t := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | node => rfl
  | swap => rfl

theorem topPair_swap (s t : MTree) : topPair s t = topPair t s := by
  cases s <;> cases t <;> simp [topPair, leafLabel, Finset.pair_comm]

theorem same_cherries {s t : MTree} (h : Same s t) : cherries s = cherries t := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | node a b h₁ h₂ ih₁ ih₂ =>
      simp only [cherries, ih₁, ih₂, topPair, same_leafLabel h₁, same_leafLabel h₂]
  | swap a b s t =>
      simp only [cherries, topPair_swap s t, Finset.union_comm (cherries s) (cherries t)]

def displayCherries : Display → Finset (Finset ℕ) :=
  Quotient.lift cherries (fun _ _ h => same_cherries h)

theorem base_not_leaf (second : Bool) (k source : ℕ) :
    leafLabel (base second k source) = none := by
  unfold base
  split_ifs <;> rfl

theorem grow_not_leaf (k source j : ℕ) {t : MTree} (h : leafLabel t = none) :
    leafLabel (grow k source j t) = none := by
  cases j with
  | zero => exact h
  | succ => rfl

theorem pair_zero_three_ne_side (j : ℕ) :
    ({0,3} : Finset ℕ) ≠ {j+4,3} := by
  intro h
  have : 0 ∈ ({j+4,3} : Finset ℕ) := by rw [←h]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  omega

theorem pair_one_three_ne_side (j : ℕ) :
    ({1,3} : Finset ℕ) ≠ {j+4,3} := by
  intro h
  have : 1 ∈ ({j+4,3} : Finset ℕ) := by rw [←h]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  omega

theorem grow_pair (k source j : ℕ) {t : MTree} (ht : leafLabel t = none)
    (a : ℕ) (ha : a = 0 ∨ a = 1) :
    ({a,3} ∈ cherries (grow k source j t)) ↔ ({a,3} ∈ cherries t) := by
  induction j with
  | zero => rfl
  | succ j ih =>
      have hn := grow_not_leaf k source j ht
      have hpair : ({a,3} : Finset ℕ) ≠ {j+4,3} := by
        rcases ha with rfl | rfl
        · exact pair_zero_three_ne_side j
        · exact pair_one_three_ne_side j
      simp only [grow, cherries, topPair, hn]
      split_ifs <;> simp [cherries, topPair, leafLabel, hpair, ih]

theorem emitted_ax (second : Bool) (k source : ℕ) :
    ({0,3} ∈ displayCherries (emitted second k source)) ↔
      second = false ∧ source = 0 := by
  change ({0,3} ∈ cherries (grow k source k (base second k source))) ↔ _
  rw [grow_pair k source k (base_not_leaf second k source) 0 (Or.inl rfl)]
  cases second <;> by_cases h0 : source = 0 <;> by_cases h1 : source = 1 <;>
    simp [base, cherryBase, specialLabel, otherLabel, cherries, topPair, leafLabel, h0, h1]

theorem emitted_bx (second : Bool) (k source : ℕ) :
    ({1,3} ∈ displayCherries (emitted second k source)) ↔
      second = true ∧ source = 0 := by
  change ({1,3} ∈ cherries (grow k source k (base second k source))) ↔ _
  rw [grow_pair k source k (base_not_leaf second k source) 1 (Or.inr rfl)]
  cases second <;> by_cases h0 : source = 0 <;> by_cases h1 : source = 1 <;>
    simp [base, cherryBase, specialLabel, otherLabel, cherries, topPair, leafLabel, h0, h1]

theorem emitted_rare_distinct (k : ℕ) : emitted false k 0 ≠ emitted true k 0 := by
  intro h
  have hx : ({0,3} : Finset ℕ) ∈ displayCherries (emitted false k 0) :=
    (emitted_ax false k 0).2 ⟨rfl,rfl⟩
  rw [h] at hx
  exact Bool.noConfusion ((emitted_ax true k 0).1 hx).1

end MTree
end RareRoute
