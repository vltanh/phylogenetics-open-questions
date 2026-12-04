module

public import Mathlib

/-! Networks are finite directed arc sets with numbered leaf labels.
A minimal sequence changes the network at every step. A displayed tree is encoded
by the hierarchy of its labelled leaf clusters after restriction to its leaf set. -/

set_option autoImplicit false

@[expose] public section

namespace CommonCps

abbrev Arc := ℕ × ℕ
abbrev Pair := ℕ × ℕ

structure Network where
  root : ℕ
  arcs : Finset Arc
  deriving DecidableEq

def Network.nodes (N : Network) : Finset ℕ :=
  insert N.root ((N.arcs.image Prod.fst) ∪ (N.arcs.image Prod.snd))

def Network.parents (N : Network) (v : ℕ) : Finset ℕ :=
  (N.arcs.filter fun e => e.2 = v).image Prod.fst

def Network.children (N : Network) (v : ℕ) : Finset ℕ :=
  (N.arcs.filter fun e => e.1 = v).image Prod.snd

def Network.inDegree (N : Network) (v : ℕ) : ℕ := (N.parents v).card

def Network.outDegree (N : Network) (v : ℕ) : ℕ := (N.children v).card

def Network.leaves (N : Network) : Finset ℕ :=
  N.nodes.filter fun v => N.outDegree v = 0

def Network.reticulations (N : Network) : Finset ℕ :=
  N.nodes.filter fun v => N.inDegree v = 2

def arcRel (A : Finset Arc) (u v : ℕ) : Prop := (u, v) ∈ A

def Network.Binary (N : Network) : Prop :=
  N.inDegree N.root = 0 ∧
  (N.outDegree N.root = 2 ∨ N.nodes = {N.root}) ∧
  (∀ v, ¬ Relation.TransGen (arcRel N.arcs) v v) ∧
  (∀ v ∈ N.nodes, v ≠ N.root →
    (N.inDegree v = 1 ∧ (N.outDegree v = 0 ∨ N.outDegree v = 2)) ∨
      (N.inDegree v = 2 ∧ N.outDegree v = 1))

def Network.TreeChild (N : Network) : Prop :=
  N.Binary ∧
    ∀ v ∈ N.nodes, N.outDegree v ≠ 0 →
      ∃ w ∈ N.children v, N.inDegree w = 1

def Network.Normal (N : Network) : Prop :=
  N.TreeChild ∧
    ∀ e ∈ N.arcs, ¬ Relation.TransGen (arcRel (N.arcs.erase e)) e.1 e.2

def Network.Tree (T : Network) : Prop := T.Binary ∧ T.reticulations = ∅

def Network.Switching (N : Network) (A : Finset Arc) : Prop :=
  A ⊆ N.arcs ∧
    (∀ e ∈ N.arcs, N.inDegree e.2 ≠ 2 → e ∈ A) ∧
    (∀ v ∈ N.reticulations, (A.filter fun e => e.2 = v).card = 1)

noncomputable def Network.hierarchy (N : Network) (A : Finset Arc) (Y : Finset ℕ) :
    Finset (Finset ℕ) := by
  classical
  exact (N.nodes.image fun u =>
    Y.filter (Relation.ReflTransGen (arcRel A) u)).erase ∅

def Network.Displays (N T : Network) : Prop :=
  T.Tree ∧ T.leaves ⊆ N.leaves ∧
    ∃ A, N.Switching A ∧
      N.hierarchy A T.leaves = T.hierarchy T.arcs T.leaves

noncomputable def Network.suppress : ℕ → Network → Network
  | 0, N => N
  | k + 1, N =>
    match (N.children N.root).toList with
    | [v] => Network.suppress k ⟨v, N.arcs.erase (N.root, v)⟩
    | _ =>
      match (N.nodes.filter fun v => N.inDegree v = 1 ∧ N.outDegree v = 1).toList with
      | [] => N
      | v :: _ =>
        let u := (N.parents v).toList.headD N.root
        let w := (N.children v).toList.headD N.root
        Network.suppress k ⟨N.root, insert (u, w) ((N.arcs.erase (u, v)).erase (v, w))⟩

noncomputable def Network.pick (N : Network) (p : Pair) : Network :=
  let (x, y) := p
  if x = y ∨ x ∉ N.leaves ∨ y ∉ N.leaves then N else
    match (N.parents x).toList, (N.parents y).toList with
    | [u], [v] =>
      if u = v then
        Network.suppress N.nodes.card ⟨N.root, N.arcs.erase (u, x)⟩
      else if N.inDegree u = 2 ∧ (v, u) ∈ N.arcs then
        Network.suppress N.nodes.card ⟨N.root, N.arcs.erase (v, u)⟩
      else N
    | _, _ => N

noncomputable def Network.reduce (N : Network) (S : List Pair) : Network :=
  S.foldl Network.pick N

def sequenceCondition : List Pair → Prop
  | [] => True
  | p :: tail =>
    ((tail.getLast?.map Prod.snd).getD p.2 = p.2 ∨ ∃ q ∈ tail, q.1 = p.2) ∧
      sequenceCondition tail

def CPS (X : Finset ℕ) (S : List Pair) : Prop :=
  (∀ p ∈ S, p.1 ≠ p.2 ∧ p.1 ∈ X ∧ p.2 ∈ X) ∧ sequenceCondition S

def Effective : Network → List Pair → Prop
  | _, [] => True
  | N, p :: tail => N.pick p ≠ N ∧ Effective (N.pick p) tail

def CommonReduction (N T : Network) (S : List Pair) : Prop :=
  CPS N.leaves S ∧ (N.reduce S).arcs = ∅ ∧ (T.reduce S).arcs = ∅

def CommonMinimal (N T : Network) : Prop :=
  ∃ S, CommonReduction N T S ∧ Effective N S

def spineWitness (m : ℕ) : Network :=
  let p := m + 1
  let q := p + m
  let r := q + 1
  let spine := (Finset.range m).image fun i => (p + i, p + i + 1)
  let sides := (Finset.range (m - 1)).image fun i => (p + i + 1, i)
  ⟨p, spine ∪ sides ∪ {(p, r), (q, r), (r, m - 1), (q, m)}⟩

def spineTarget (m : ℕ) : Network :=
  let p := m + 1
  let spine := (Finset.range (m - 2)).image fun i => (p + i + 1, p + i + 2)
  let sides := (Finset.range (m - 1)).image fun i => (p + i + 1, i)
  ⟨p + 1, insert (p + m - 1, m - 1) (spine ∪ sides)⟩

def normalWitness : Network :=
  ⟨5, {(5, 6), (5, 8), (6, 0), (6, 7), (7, 11), (7, 10), (8, 12), (8, 9),
       (9, 11), (9, 3), (10, 12), (10, 4), (11, 1), (12, 2)}⟩

def normalTarget : Network := ⟨13, {(13, 14), (13, 1), (14, 0), (14, 2)}⟩

end CommonCps

namespace CommonCpsChallenge

open CommonCps

/-- The one-reticulation family with exactly one omitted leaf. -/
theorem spine_counterexample (m : ℕ) (hm : 3 ≤ m) :
    (spineWitness m).TreeChild ∧ (spineWitness m).leaves.card = m + 1 ∧
      (spineWitness m).reticulations.card = 1 ∧ (spineTarget m).leaves.card = m ∧
      (spineWitness m).Displays (spineTarget m) ∧
      ¬ CommonMinimal (spineWitness m) (spineTarget m) := by
  sorry

/-- Three or fewer input leaves cannot give a binary counterexample. -/
theorem no_smaller_binary_counterexample (N T : Network)
    (hN : N.TreeChild) (hsize : N.leaves.card ≤ 3) (hT : N.Displays T) :
    CommonMinimal N T := by
  sorry

/-- The explicit five-leaf normal network gives a second counterexample. -/
theorem normal_counterexample :
    normalWitness.Normal ∧ normalWitness.leaves.card = 5 ∧
      normalWitness.reticulations.card = 2 ∧ normalWitness.Displays normalTarget ∧
      ¬ CommonMinimal normalWitness normalTarget := by
  sorry

/-- For a normal network zero or one reticulation always admits a common minimal CPS. -/
theorem normal_one_reticulation (N T : Network)
    (hN : N.Normal) (hcount : N.reticulations.card ≤ 1) (hT : N.Displays T) :
    CommonMinimal N T := by
  sorry

/-- If ineffective picks are admitted, every such tree admits a common CPS. -/
theorem common_with_ineffective_picks (N T : Network)
    (hN : N.TreeChild) (hT : T.Tree) (hY : T.leaves ⊆ N.leaves) :
    ∃ S, CommonReduction N T S ∧
      S.length ≤ N.leaves.card + N.reticulations.card + T.leaves.card - 2 := by
  sorry

end CommonCpsChallenge
