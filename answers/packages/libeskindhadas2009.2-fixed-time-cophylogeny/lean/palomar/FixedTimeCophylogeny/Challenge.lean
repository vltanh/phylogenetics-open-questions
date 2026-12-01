import Mathlib

namespace FixedTimeCophylogeny

abbrev Color := Fin 3

abbrev HostVertex := Fin 12

abbrev HostEdge := Fin 16

def hSource : HostEdge → HostVertex :=
  ![0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 7, 8, 9, 10]

def hTarget : HostEdge → HostVertex :=
  ![1, 3, 2, 4, 5, 6, 7, 6, 8, 7, 8, 9, 9, 10, 10, 11]

def hTime (m : ℕ) : HostVertex → ℕ :=
  ![1, m+1, m+2, m+3, m+3, m+3, m+4, m+4, m+4,
    m+9, m+10, m+11]

def live (m t : ℕ) (e : HostEdge) : Prop :=
  hTime m (hSource e) < t ∧ t ≤ hTime m (hTarget e)

def descendants : HostVertex → Finset HostVertex :=
  ![Finset.univ,
    {1,2,3,4,5,6,7,8,9,10,11},
    {2,4,5,6,7,8,9,10,11},
    {3,6,7,9,10,11}, {4,6,8,9,10,11}, {5,7,8,9,10,11},
    {6,9,10,11}, {7,9,10,11}, {8,10,11}, {9,10,11}, {10,11}, {11}]

def reaches (u v : HostVertex) : Prop := v ∈ descendants u

def pathWithin : ℕ → HostVertex → HostVertex → Bool
  | 0, u, v => decide (u = v)
  | k+1, u, v => decide (u = v ∨ ∃ e : HostEdge,
      hSource e = u ∧ pathWithin k (hTarget e) v = true)

def stays (parent child : HostEdge) : Prop :=
  parent = child ∨ reaches (hTarget parent) (hSource child)

def through (first child : HostEdge) : Prop :=
  first = child ∨ reaches (hTarget first) (hSource child)

def fork (parent left right : HostEdge) : Prop :=
  ∃ a b : HostEdge, a ≠ b ∧ hSource a = hTarget parent ∧
    hSource b = hTarget parent ∧ through a left ∧ through b right

def pairEdge : Color → HostEdge := ![1,3,4]

def colorEdge : Color → HostEdge := ![11,12,13]

def readColor (e : HostEdge) : Color :=
  if e = 11 then 0 else if e = 12 then 1 else 2

def pairOf (a b : Color) : Color :=
  if a = 0 ∨ b = 0 then (if a = 1 ∨ b = 1 then 0 else 1) else 2

structure Incidence (n m : ℕ) where
  port : (Fin m × Fin 2) ≃ (Fin n × Fin 4)
  noLoop : ∀ e, (port (e, 0)).1 ≠ (port (e, 1)).1

def attach : Fin 4 → Fin 3 := ![0,0,1,2]

def endpoint {n m : ℕ} (I : Incidence n m) (e : Fin m) (side : Fin 2) : Fin n :=
  (I.port (e, side)).1

def portMerge {n m : ℕ} (I : Incidence n m) (e : Fin m) (side : Fin 2) : Fin 3 :=
  attach (I.port (e, side)).2

abbrev ParasiteNode (n m : ℕ) :=
  Fin (m-1) ⊕ (Fin m ⊕ ((Fin n × Fin 3) ⊕ Fin n))

structure Assignment (n m : ℕ) where
  stem : Fin (m-1) → HostEdge
  test : Fin m → HostEdge
  merge : Fin n → Fin 3 → HostEdge
  tip : Fin n → HostEdge

def timed {n m : ℕ} (A : Assignment n m) : Prop :=
  (∀ i, live m (i.val+2) (A.stem i)) ∧
  (∀ e, live m (m+3) (A.test e)) ∧
  (∀ v j, live m (m+5+j.val) (A.merge v j)) ∧
  (∀ v, A.tip v = 15)

def allowed {n m : ℕ} (A : Assignment n m) : Prop :=
  (∀ i, A.stem i = 0) ∧
  (∀ e, ∃ k, A.test e = pairEdge k) ∧
  (∀ v j, ∃ c, A.merge v j = colorEdge c) ∧
  (∀ v, A.tip v = 15)

def firstChild {n m : ℕ} (A : Assignment n m) (i : Fin (m-1)) : HostEdge :=
  A.test ⟨i.val, by have := i.isLt; omega⟩

def secondChild {n m : ℕ} (hm : 2 ≤ m) (A : Assignment n m)
    (i : Fin (m-1)) : HostEdge :=
  if h : i.val+1 < m-1 then A.stem ⟨i.val+1,h⟩
  else A.test ⟨m-1, by omega⟩

def localRules {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m)
    (A : Assignment n m) : Prop :=
  (∀ i, stays (A.stem i) (firstChild A i) ∨
    stays (A.stem i) (secondChild hm A i)) ∧
  (∀ e, fork (A.test e)
    (A.merge (endpoint I e 0) (portMerge I e 0))
    (A.merge (endpoint I e 1) (portMerge I e 1))) ∧
  (∀ v, stays (A.merge v 0) (A.merge v 1) ∧
    stays (A.merge v 1) (A.merge v 2) ∧ stays (A.merge v 2) (A.tip v))

def feasible {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m)
    (A : Assignment n m) : Prop := timed A ∧ localRules I hm A

def proper {n m : ℕ} (I : Incidence n m) (c : Fin n → Color) : Prop :=
  ∀ e, c (endpoint I e 0) ≠ c (endpoint I e 1)

def decode {n m : ℕ} (A : Assignment n m) (v : Fin n) : Color :=
  readColor (A.merge v 0)

def encode {n m : ℕ} (I : Incidence n m) (c : Fin n → Color) : Assignment n m where
  stem := fun _ => 0
  test := fun e => pairEdge (pairOf (c (endpoint I e 0)) (c (endpoint I e 1)))
  merge := fun v _ => colorEdge (c v)
  tip := fun _ => 15

def fixedScore (m n : ℕ) : ℕ := 2*(m-1)+3*n

def HArc (u v : HostVertex) : Prop := ∃ e : HostEdge, hSource e = u ∧ hTarget e = v

abbrev stemNode {n m : ℕ} (i : Fin (m-1)) : ParasiteNode n m := Sum.inl i

abbrev testNode {n m : ℕ} (e : Fin m) : ParasiteNode n m := Sum.inr (Sum.inl e)

abbrev mergeNode {n m : ℕ} (v : Fin n) (j : Fin 3) : ParasiteNode n m :=
  Sum.inr (Sum.inr (Sum.inl (v,j)))

abbrev tipNode {n m : ℕ} (v : Fin n) : ParasiteNode n m :=
  Sum.inr (Sum.inr (Sum.inr v))

def pTime {n m : ℕ} : ParasiteNode n m → ℕ
  | Sum.inl i => i.val+2
  | Sum.inr (Sum.inl _) => m+3
  | Sum.inr (Sum.inr (Sum.inl (_,j))) => m+5+j.val
  | Sum.inr (Sum.inr (Sum.inr _)) => m+11

def position {n m : ℕ} (A : Assignment n m) : ParasiteNode n m → HostEdge
  | Sum.inl i => A.stem i
  | Sum.inr (Sum.inl e) => A.test e
  | Sum.inr (Sum.inr (Sum.inl (v,j))) => A.merge v j
  | Sum.inr (Sum.inr (Sum.inr v)) => A.tip v

inductive PArc {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m) :
    ParasiteNode n m → ParasiteNode n m → Prop
  | stem_test (i : Fin (m-1)) :
      PArc I hm (stemNode i) (testNode ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le m 1)⟩)
  | stem_next (i j : Fin (m-1)) (h : j.val = i.val+1) :
      PArc I hm (stemNode i) (stemNode j)
  | stem_last (i : Fin (m-1)) (h : i.val+1 = m-1) :
      PArc I hm (stemNode i) (testNode ⟨m-1, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hm) (Nat.zero_lt_succ 0)⟩)
  | test_side (e : Fin m) (side : Fin 2) :
      PArc I hm (testNode e) (mergeNode (endpoint I e side) (portMerge I e side))
  | merge_next (v : Fin n) (i j : Fin 3) (h : j.val = i.val+1) :
      PArc I hm (mergeNode v i) (mergeNode v j)
  | merge_tip (v : Fin n) : PArc I hm (mergeNode v ⟨2, Nat.lt_succ_self 2⟩) (tipNode v)

abbrev PReach {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m) :=
  Relation.ReflTransGen (PArc I hm)

def pRoot {n m : ℕ} (hm : 2 ≤ m) : ParasiteNode n m := stemNode ⟨0, Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hm)⟩

def parentTest {n m : ℕ} (I : Incidence n m) (v : Fin n) (j : Fin 4) :
    ParasiteNode n m := testNode (I.port.symm (v,j)).1

def pParents {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m) :
    ParasiteNode n m → List (ParasiteNode n m)
  | Sum.inl i => if h : i.val = 0 then []
      else [stemNode ⟨i.val-1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩]
  | Sum.inr (Sum.inl e) => if h : e.val < m-1 then [stemNode ⟨e.val,h⟩]
      else [stemNode ⟨m-2, Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hm) (Nat.lt_succ_self 1)⟩]
  | Sum.inr (Sum.inr (Sum.inl (v,j))) =>
      ![[parentTest I v ⟨0, Nat.zero_lt_succ 3⟩,parentTest I v ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩],
        [mergeNode v ⟨0, Nat.zero_lt_succ 2⟩,parentTest I v ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))⟩],
        [mergeNode v ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩,parentTest I v ⟨3, Nat.lt_succ_self 3⟩]] j
  | Sum.inr (Sum.inr (Sum.inr v)) => [mergeNode v ⟨2, Nat.lt_succ_self 2⟩]

def pChildren {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m) :
    ParasiteNode n m → List (ParasiteNode n m)
  | Sum.inl i => [testNode ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le m 1)⟩,
      if h : i.val+1 < m-1 then stemNode ⟨i.val+1,h⟩
        else testNode ⟨m-1, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hm) (Nat.zero_lt_succ 0)⟩]
  | Sum.inr (Sum.inl e) =>
      [mergeNode (endpoint I e ⟨0, Nat.zero_lt_succ 1⟩) (portMerge I e ⟨0, Nat.zero_lt_succ 1⟩),
       mergeNode (endpoint I e ⟨1, Nat.lt_succ_self 1⟩) (portMerge I e ⟨1, Nat.lt_succ_self 1⟩)]
  | Sum.inr (Sum.inr (Sum.inl (v,j))) =>
      ![[mergeNode v ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩],[mergeNode v ⟨2, Nat.lt_succ_self 2⟩],[tipNode v]] j
  | Sum.inr (Sum.inr (Sum.inr _)) => []

def eventValid (m t : ℕ) (parent : HostEdge) (children : List HostEdge) : Prop :=
  if children = [] then True else
  if t = hTime m (hTarget parent) then
    match children with
    | [a,b] => fork parent a b
    | [a] => ∃ f : HostEdge, hSource f = hTarget parent ∧ through f a
    | _ => False
  else
    (∃ c ∈ children, stays parent c) ∧
    (∀ c ∈ children, stays parent c ∨
      ∃ landing : HostEdge, live m t landing ∧ stays landing c)

def generalFeasible {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m)
    (A : Assignment n m) : Prop :=
  timed A ∧ ∀ v : ParasiteNode n m,
    eventValid m (pTime v) (position A v)
      ((pChildren I hm v).map (position A))

end FixedTimeCophylogeny

namespace FixedTimeCophylogenyChallenge
open FixedTimeCophylogeny

theorem reachability_is_closure (u v : HostVertex) :
    reaches u v ↔ Relation.ReflTransGen HArc u v := by
  sorry

theorem host_binary : ∀ v : HostVertex,
    let i := ((Finset.univ : Finset HostEdge).filter (fun e => hTarget e = v)).card
    let o := ((Finset.univ : Finset HostEdge).filter (fun e => hSource e = v)).card
    (v = 0 ∧ i = 0 ∧ o = 1) ∨ (i = 1 ∧ o = 2) ∨
      (i = 2 ∧ o = 1) ∨ (v = 11 ∧ i = 1 ∧ o = 0) := by
  sorry

theorem host_reticulation_count :
    ((Finset.univ : Finset HostVertex).filter (fun v =>
      ((Finset.univ : Finset HostEdge).filter (fun e => hTarget e = v)).card = 2)).card = 5 := by
  sorry

theorem fork_table (k a b : Color) :
    fork (pairEdge k) (colorEdge a) (colorEdge b) ↔
      a ≠ b ∧ k = pairOf a b := by
  sorry

theorem association_map_bijection {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m) :
    Nonempty ({c : Fin n → Color // proper I c} ≃
      {A : Assignment n m // feasible I hm A}) := by
  sorry

theorem parasite_node_count (n m : ℕ) (hm : 2 ≤ m) :
    Fintype.card (ParasiteNode n m) = 2*m+4*n-1 := by
  sorry

theorem admissible_time_bound (n m : ℕ) (hm : 2 ≤ m) :
    m+11 ≤ 12 + Fintype.card (ParasiteNode n m) := by
  sorry

theorem parasite_arcs_increase {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m)
    {u v : ParasiteNode n m} (h : PArc I hm u v) : pTime u < pTime v := by
  sorry

theorem root_reaches_every_node {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m)
    (v : ParasiteNode n m) : PReach I hm (pRoot hm) v := by
  sorry

theorem feasible_all_arcs_stay {n m : ℕ} {I : Incidence n m} {hm : 2 ≤ m}
    {A : Assignment n m} (hA : feasible I hm A)
    {u v : ParasiteNode n m} (h : PArc I hm u v) :
    stays (position A u) (position A v) := by
  sorry

theorem parents_spec {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m)
    (x y : ParasiteNode n m) : PArc I hm x y ↔ x ∈ pParents I hm y := by
  sorry

theorem children_spec {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m)
    (x y : ParasiteNode n m) : PArc I hm x y ↔ y ∈ pChildren I hm x := by
  sorry

theorem parents_nodup {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m)
    (v : ParasiteNode n m) : (pParents I hm v).Nodup := by
  sorry

theorem children_nodup {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m)
    (v : ParasiteNode n m) : (pChildren I hm v).Nodup := by
  sorry

theorem parasite_binary_degrees {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m)
    (v : ParasiteNode n m) :
    (v = pRoot hm ∧ (pParents I hm v).length = 0 ∧ (pChildren I hm v).length = 2) ∨
    ((pParents I hm v).length = 1 ∧ (pChildren I hm v).length = 2) ∨
    ((pParents I hm v).length = 2 ∧ (pChildren I hm v).length = 1) ∨
    ((pParents I hm v).length = 1 ∧ (pChildren I hm v).length = 0) := by
  sorry

theorem parasite_reticulation_count {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m) :
    Nat.card {v : ParasiteNode n m //
      Nat.card {u : ParasiteNode n m // PArc I hm u v} = 2} = 3*n := by
  sorry

theorem event_semantics_specialization {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m)
    (A : Assignment n m) : generalFeasible I hm A ↔ feasible I hm A := by
  sorry

theorem source_feasibility_iff_coloring {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m) :
    (∃ A, generalFeasible I hm A) ↔ ∃ c, proper I c := by
  sorry

theorem source_association_map_bijection {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m) :
    Nonempty ({c : Fin n → Color // proper I c} ≃
      {A : Assignment n m // generalFeasible I hm A}) := by
  sorry

end FixedTimeCophylogenyChallenge
