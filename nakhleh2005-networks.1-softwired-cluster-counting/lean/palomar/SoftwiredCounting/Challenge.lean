import Mathlib

/-! Independent Palomar challenge for the literal switching graph, cluster
count and one-query decoder. Only Mathlib is imported. The elementary endpoint
inequality copied below makes the explicitly constructed multigraph loopless;
no counting or graph-interpretation theorem is imported or assumed.
The eight target holes are intentional. Solution and the library have none.
This source package has not been compiled or kernel checked. -/

-- BEGIN SHARED DEFINITIONS
namespace SoftwiredCounting

/-- A loopless multigraph: edge occurrences, including parallel occurrences, are named. -/
structure EdgeData (n m : ℕ) where
  left : Fin m → Fin n
  right : Fin m → Fin n
  distinct : ∀ e, left e ≠ right e

inductive Label (n m : ℕ)
  | anchor (side : Bool)
  | marker (vertex : Fin n)
  | edge (occurrence : Fin m)
  deriving DecidableEq, Fintype

/-- Endpoints `top b n` and `track i m` are labelled leaves. -/
inductive Vertex (n m : ℕ)
  | root
  | top (side : Bool) (position : Fin (n + 1))
  | selector (vertex : Fin n)
  | track (vertex : Fin n) (position : Fin (m + 1))
  | join (occurrence : Fin m)
  | edge (occurrence : Fin m)
  deriving DecidableEq, Fintype

def leafVertex {n m : ℕ} : Label n m → Vertex n m
  | .anchor b => .top b (Fin.last n)
  | .marker i => .track i (Fin.last m)
  | .edge e => .edge e

def selected {n m : ℕ} (G : EdgeData n m) (q : Fin m → Bool) (e : Fin m) : Fin n :=
  if q e then G.right e else G.left e

/-- Literal arcs after both stages of incoming-parent selection. -/
inductive Step {n m : ℕ} (G : EdgeData n m) (a : Fin n → Bool) (q : Fin m → Bool) :
    Vertex n m → Vertex n m → Prop
  | rootTop (b : Bool) : Step G a q .root (.top b 0)
  | topNext (b : Bool) (i : Fin n) :
      Step G a q (.top b i.castSucc) (.top b i.succ)
  | topSelector (i : Fin n) :
      Step G a q (.top (a i) i.castSucc) (.selector i)
  | selectorTrack (i : Fin n) : Step G a q (.selector i) (.track i 0)
  | trackNext (i : Fin n) (e : Fin m) :
      Step G a q (.track i e.castSucc) (.track i e.succ)
  | trackJoin (e : Fin m) :
      Step G a q (.track (selected G q e) e.castSucc) (.join e)
  | joinLeaf (e : Fin m) : Step G a q (.join e) (.edge e)

def Reaches {n m : ℕ} (G : EdgeData n m) (a : Fin n → Bool) (q : Fin m → Bool)
    (v : Vertex n m) (l : Label n m) : Prop :=
  Relation.ReflTransGen (Step G a q) v (leafVertex l)

/-- Explicit candidate descendant relation; its equality with paths is proved. -/
def Desc {n m : ℕ} (G : EdgeData n m) (a : Fin n → Bool) (q : Fin m → Bool) :
    Vertex n m → Label n m → Prop
  | .root, _ => True
  | .top b _, .anchor c => c = b
  | .top b i, .marker v => i.val ≤ v.val ∧ a v = b
  | .top b i, .edge e => i.val ≤ (selected G q e).val ∧ a (selected G q e) = b
  | .selector i, .marker v => v = i
  | .selector i, .edge e => selected G q e = i
  | .selector _, .anchor _ => False
  | .track i _, .marker v => v = i
  | .track i j, .edge e => j.val ≤ e.val ∧ selected G q e = i
  | .track _ _, .anchor _ => False
  | .join e, .edge f => f = e
  | .join _, _ => False
  | .edge e, .edge f => f = e
  | .edge _, _ => False

noncomputable def cluster {n m : ℕ} (G : EdgeData n m)
    (a : Fin n → Bool) (q : Fin m → Bool) (v : Vertex n m) : Finset (Label n m) := by
  classical
  exact Finset.univ.filter (Desc G a q v)

/-- Proper clusters follow the original edge-induced convention: the full set is absent. -/
def IsProperCluster {n m : ℕ} (G : EdgeData n m) (C : Finset (Label n m)) : Prop :=
  C ≠ Finset.univ ∧ ∃ a q v, C = cluster G a q v

noncomputable def properClusters {n m : ℕ} (G : EdgeData n m) :
    Finset (Finset (Label n m)) := by
  classical
  exact Finset.univ.powerset.filter (IsProperCluster G)

def cut {n m : ℕ} (G : EdgeData n m) (a : Fin n → Bool) : Finset (Fin m) :=
  Finset.univ.filter (fun e => a (G.left e) ≠ a (G.right e))

def incident {n m : ℕ} (G : EdgeData n m) (i : Fin n) : Finset (Fin m) :=
  Finset.univ.filter (fun e => G.left e = i ∨ G.right e = i)

def partitionFunction {n m : ℕ} (G : EdgeData n m) : ℕ :=
  ∑ a : Fin n → Bool, 2 ^ (cut G a).card

abbrev MainCode {n m : ℕ} (G : EdgeData n m) :=
  Σ a : Fin n → Bool, ({e : Fin m // e ∈ cut G a} → Bool)

abbrev LocalCode {n m : ℕ} (G : EdgeData n m) :=
  Σ i : Fin n, ({e : Fin m // e ∈ incident G i} → Bool)

abbrev ClusterCode {n m : ℕ} (G : EdgeData n m) :=
  (Bool × MainCode G) ⊕ (LocalCode G ⊕ Fin m)

def mainEdge {n m : ℕ} (G : EdgeData n m) (c : MainCode G) (e : Fin m) : Bool :=
  if h : e ∈ cut G c.1 then c.2 ⟨e, h⟩ else c.1 (G.left e)

def localEdge {n m : ℕ} (G : EdgeData n m) (c : LocalCode G) (e : Fin m) : Bool :=
  if h : e ∈ incident G c.1 then c.2 ⟨e, h⟩ else false

def Encoded {n m : ℕ} (G : EdgeData n m) : ClusterCode G → Label n m → Prop
  | .inl (b, _), .anchor c => c = b
  | .inl (_, code), .marker v => code.1 v = true
  | .inl (_, code), .edge e => mainEdge G code e = true
  | .inr (.inl code), .marker v => v = code.1
  | .inr (.inl code), .edge e => localEdge G code e = true
  | .inr (.inl _), .anchor _ => False
  | .inr (.inr e), .edge f => f = e
  | .inr (.inr _), _ => False

noncomputable def encode {n m : ℕ} (G : EdgeData n m) (c : ClusterCode G) :
    Finset (Label n m) := by
  classical
  exact Finset.univ.filter (Encoded G c)

section ArcDefinition
variable {n m : ℕ} (G : EdgeData n m)
def Arc (u v : Vertex n m) : Prop := ∃ a q, Step G a q u v
end ArcDefinition

section ContractionDefinitions
variable {W L : Type*} [DecidableEq W]
def contractedArc (R : W → W → Prop) (x : W)
    (u v : {w : W // w ≠ x}) : Prop :=
  R u.val v.val ∨ (R u.val x ∧ R x v.val)

/-- A removed unary vertex is represented by its unique retained successor. -/
def collapseVertex (x y : W) (hy : y ≠ x) (u : W) : {w : W // w ≠ x} :=
  if hu : u = x then ⟨y, hy⟩ else ⟨u, hu⟩
end ContractionDefinitions

end SoftwiredCounting

namespace SoftwiredAmplification
variable {α : Type*} [DecidableEq α]

def topCount (s : Finset α) (score : α → ℕ) (D : ℕ) : ℕ :=
  (s.filter (fun a => score a = D)).card

def cutBit (a b : Bool) : ℕ := if a = b then 0 else 1

def triangleWeight (pivot a b : Bool) : ℕ :=
  cutBit pivot a + cutBit a b + cutBit b pivot

end SoftwiredAmplification

namespace SoftwiredCounting
open SoftwiredAmplification
variable {n m : ℕ} (H : EdgeData n m)

def independentAssignments : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun a => ∀ e : Fin m,
    ¬(a (H.left e) = true ∧ a (H.right e) = true))

abbrev Spin (n : ℕ) := Bool × (Fin n → Bool)

def triangleScore (p : Spin n) : ℕ :=
  ∑ e : Fin m, triangleWeight p.1 (p.2 (H.left e)) (p.2 (H.right e))

def replicatedEdgeEquiv (m k : ℕ) : ((Fin m × Fin 3) × Fin k) ≃ Fin (m * 3 * k) :=
  (Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin k))).trans finProdFinEquiv

def triangleLeft (e : Fin m) (t : Fin 3) : Fin (n + 1) :=
  if t.val = 0 then Fin.last n
  else if t.val = 1 then (H.left e).castSucc else (H.right e).castSucc

def triangleRight (e : Fin m) (t : Fin 3) : Fin (n + 1) :=
  if t.val = 0 then (H.left e).castSucc
  else if t.val = 1 then (H.right e).castSucc else Fin.last n

theorem triangle_distinct (e : Fin m) (t : Fin 3) :
    triangleLeft H e t ≠ triangleRight H e t := by
  fin_cases t
  · intro h
    have hv := congrArg Fin.val h
    have := (H.left e).isLt
    simp [triangleLeft, triangleRight] at hv
    omega
  · simpa [triangleLeft, triangleRight] using H.distinct e
  · intro h
    have hv := congrArg Fin.val h
    have := (H.right e).isLt
    simp [triangleLeft, triangleRight] at hv
    omega

/-- One labelled triangle per source edge, with k parallel copies of each triangle edge. -/
def amplifiedData (k : ℕ) : EdgeData (n + 1) (m * 3 * k) where
  left e :=
    let p := (replicatedEdgeEquiv m k).symm e
    triangleLeft H p.1.1 p.1.2
  right e :=
    let p := (replicatedEdgeEquiv m k).symm e
    triangleRight H p.1.1 p.1.2
  distinct e := triangle_distinct H _ _

end SoftwiredCounting
-- END SHARED DEFINITIONS

namespace SoftwiredCountingChallenge
open SoftwiredCounting SoftwiredAmplification

section
variable {n m : ℕ} (G : EdgeData n m) (a : Fin n → Bool) (q : Fin m → Bool)

theorem reaches_iff_desc (v : Vertex n m) (l : Label n m) :
    Reaches G a q v l ↔ Desc G a q v l := by
  sorry
end

section
variable {n m : ℕ} (G : EdgeData n m)

theorem exact_cluster_count :
    (properClusters G).card =
      2 * partitionFunction G + (∑ i : Fin n, 2 ^ (incident G i).card) + m := by
  sorry
end

section
variable {n m : ℕ} (G : EdgeData n m)

theorem root_inclusive_count :
    (insert Finset.univ (properClusters G)).card =
      2 * partitionFunction G + (∑ i : Fin n, 2 ^ (incident G i).card) + m + 1 := by
  sorry
end

section
variable {n m : ℕ} (G : EdgeData n m)

theorem acyclic (v : Vertex n m) : ¬ Relation.TransGen (Arc G) v v := by
  sorry
end

section
variable {n m : ℕ} (G : EdgeData n m)

theorem no_shortcut {u v w : Vertex n m} (huv : Arc G u v) (huw : Arc G u w)
    (hne : w ≠ v) : ¬ Relation.ReflTransGen (Arc G) w v := by
  sorry
end

section
variable {W L : Type*} [DecidableEq W]

theorem contraction_preserves_cluster_family (R : W → W → Prop) (leaf : L → W)
    (x y : W) (hy : y ≠ x) (hxy : R x y) (only : ∀ z, R x z → z = y)
    (leaf_kept : ∀ l, leaf l ≠ x) (C : Set L) :
    (∃ u : W, C = {l | Relation.ReflTransGen R u (leaf l)}) ↔
      (∃ u : {w : W // w ≠ x},
        C = {l | Relation.ReflTransGen (contractedArc R x) u ⟨leaf l, leaf_kept l⟩}) := by
  sorry
end

section
variable {n m : ℕ} (H : EdgeData n m)

theorem triangle_top_count :
    topCount Finset.univ (triangleScore H) (2 * m) =
      2 * (independentAssignments H).card := by
  sorry
end

section
variable {n m : ℕ} (H : EdgeData n m)

theorem cluster_count_recovers_independent_sets :
    let G := amplifiedData H (n + 2)
    ((properClusters G).card - (∑ i : Fin (n + 1), 2 ^ (incident G i).card)
      - m * 3 * (n + 2)) / 2 ^ (2 * (n + 2) * m + 2) =
        (independentAssignments H).card := by
  sorry
end

end SoftwiredCountingChallenge
