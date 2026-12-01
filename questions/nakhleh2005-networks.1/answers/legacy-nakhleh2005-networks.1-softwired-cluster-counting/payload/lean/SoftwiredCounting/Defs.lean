import Mathlib

/-!
# Concrete network and cluster definitions

The intermediate graph retains harmless indegree-one/outdegree-one vertices along
each variable spine. Its arcs and its switched reachability are explicit. Removing
these subdivisions yields the simple binary network in the manuscript and Python
construction. No displayed-cluster identity is assumed in these definitions.
-/

namespace SoftwiredCounting

-- BEGIN SHARED DEFINITIONS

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

-- END SHARED DEFINITIONS

@[simp] theorem mem_cluster {n m : ℕ} (G : EdgeData n m) a q v l :
    l ∈ cluster G a q v ↔ Desc G a q v l := by
  classical
  simp [cluster]

@[simp] theorem mem_encode {n m : ℕ} (G : EdgeData n m) c l :
    l ∈ encode G c ↔ Encoded G c l := by
  classical
  simp [encode]

@[simp] theorem mem_properClusters {n m : ℕ} (G : EdgeData n m) C :
    C ∈ properClusters G ↔ IsProperCluster G C := by
  classical
  simp [properClusters]

@[simp] theorem mem_cut {n m : ℕ} (G : EdgeData n m) a e :
    e ∈ cut G a ↔ a (G.left e) ≠ a (G.right e) := by simp [cut]

@[simp] theorem mem_incident {n m : ℕ} (G : EdgeData n m) i e :
    e ∈ incident G i ↔ G.left e = i ∨ G.right e = i := by simp [incident]

theorem selected_incident {n m : ℕ} (G : EdgeData n m) q e :
    e ∈ incident G (selected G q e) := by
  unfold selected
  cases h : q e <;> simp [h]

end SoftwiredCounting
