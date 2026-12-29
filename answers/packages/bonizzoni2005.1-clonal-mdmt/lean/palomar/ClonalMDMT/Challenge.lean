import Mathlib

/-! Primitive binary trees, node paths, weak ancestor-preserving maps, and costs.
This file is copied verbatim into the independent Palomar Challenge.
No optimum, reduction, or correctness property is assumed by a definition. -/

namespace ClonalMDMT

abbrev Path := List Bool

def Prefix (p q : Path) : Prop := ∃ t, q = p ++ t

def branch (d : ℕ) : Path := List.replicate d true

inductive Species (α : Type)
  | leaf : α → Species α
  | fork : Species α → Species α → Species α
  deriving DecidableEq

def Species.leaves : Species α → List α
  | .leaf a => [a]
  | .fork L R => L.leaves ++ R.leaves

/-- Exactly one occurrence of each species label. -/
def Species.unique : Species α → Prop
  | .leaf _ => True
  | .fork L R => L.unique ∧ R.unique ∧
      ∀ a, a ∈ L.leaves → a ∈ R.leaves → False

inductive LeafAt : Species α → Path → α → Prop
  | here (a : α) : LeafAt (.leaf a) [] a
  | left {L R : Species α} {p : Path} {a : α} :
      LeafAt L p a → LeafAt (.fork L R) (false :: p) a
  | right {L R : Species α} {p : Path} {a : α} :
      LeafAt R p a → LeafAt (.fork L R) (true :: p) a

/-- A clonal gene-tree shape; internal duplication weights may be any naturals. -/
inductive Shape
  | leaf
  | fork : ℕ → Shape → Shape → Shape
  deriving DecidableEq

inductive Gene (α : Type)
  | leaf : α → Gene α
  | fork : ℕ → Gene α → Gene α → Gene α
  deriving DecidableEq

def Gene.leaves : Gene α → List α
  | .leaf a => [a]
  | .fork _ L R => L.leaves ++ R.leaves

def clone (a : α) : Shape → Gene α
  | .leaf => .leaf a
  | .fork w L R => .fork w (clone a L) (clone a R)

/-- Distinct singleton species along a spine ending at the clonal subtree. -/
def pad (bs : List α) (G : Gene α) : Gene α :=
  match bs with
  | [] => G
  | b :: rest => .fork 1 (.leaf b) (pad rest G)

def caterpillar (bs : List α) (a : α) : Species α :=
  match bs with
  | [] => .leaf a
  | b :: rest => .fork (.leaf b) (caterpillar rest a)

/-- A leaf-preserving ancestor map, indexed by its root image.
No separation of the two child images is required. -/
inductive Placement (S : Species α) : Gene α → Path → Type
  | leaf {a : α} {p : Path} (atLeaf : LeafAt S p a) :
      Placement S (.leaf a) p
  | fork {w : ℕ} {L R : Gene α} {p q r : Path}
      (leftBelow : Prefix p q) (rightBelow : Prefix p r)
      (leftMap : Placement S L q) (rightMap : Placement S R r) :
      Placement S (.fork w L R) p

def Placement.cost : {G : Gene α} → {p : Path} → Placement S G p → ℕ
  | .leaf _, _, .leaf _ => 0
  | .fork w _ _, p, @Placement.fork _ _ _ _ _ _ q r _ _ l rr =>
      l.cost + rr.cost + if p = q ∨ p = r then w else 0

/-- The original weaker map convention: a gene leaf may map to an ancestor
of its own species leaf. Cluster containment and ancestor preservation follow
from these primitive constraints. -/
inductive WeakPlacement (S : Species α) : Gene α → Path → Type
  | leaf {a : α} {p q : Path} (atLeaf : LeafAt S q a)
      (aboveLeaf : Prefix p q) : WeakPlacement S (.leaf a) p
  | fork {w : ℕ} {L R : Gene α} {p q r : Path}
      (leftBelow : Prefix p q) (rightBelow : Prefix p r)
      (leftMap : WeakPlacement S L q) (rightMap : WeakPlacement S R r) :
      WeakPlacement S (.fork w L R) p

def WeakPlacement.cost : {G : Gene α} → {p : Path} → WeakPlacement S G p → ℕ
  | .leaf _, _, .leaf _ _ => 0
  | .fork w _ _, p, @WeakPlacement.fork _ _ _ _ _ _ q r _ _ l rr =>
      l.cost + rr.cost + if p = q ∨ p = r then w else 0

/-- Keep/suppress decisions on the clonal tree. A split consumes one unit
of depth on every descendant path; a duplication consumes none. -/
inductive Plan : Shape → Type
  | leaf : Plan .leaf
  | dup {w : ℕ} {L R : Shape} : Plan L → Plan R → Plan (.fork w L R)
  | split {w : ℕ} {L R : Shape} : Plan L → Plan R → Plan (.fork w L R)

def Plan.height : {T : Shape} → Plan T → ℕ
  | _, .leaf => 0
  | _, .dup l r => max l.height r.height
  | _, .split l r => 1 + max l.height r.height

def Plan.cost : {T : Shape} → Plan T → ℕ
  | _, .leaf => 0
  | .fork w _ _, .dup l r => w + l.cost + r.cost
  | _, .split l r => l.cost + r.cost

def dp : Shape → ℕ → ℕ
  | .leaf, _ => 0
  | .fork w L R, 0 => w + dp L 0 + dp R 0
  | .fork w L R, k + 1 =>
      min (w + dp L (k + 1) + dp R (k + 1)) (dp L k + dp R k)

/-- Minimum of k + dp T k over 0 ≤ k ≤ p, computed without any tree search. -/
def optimum (T : Shape) : ℕ → ℕ
  | 0 => dp T 0
  | p + 1 => min (optimum T p) (p + 1 + dp T (p + 1))

def Target (S : Species α) (bs : List α) (a : α) : Prop :=
  S.unique ∧ S.leaves.Perm (bs ++ [a])

def Achievable (a : α) (bs : List α) (T : Shape) : Set ℕ :=
  {c | ∃ S : Species α, Target S bs a ∧
    ∃ p : Path, ∃ M : WeakPlacement S (pad bs (clone a T)) p, M.cost = c}

def perfect : ℕ → Shape
  | 0 => .leaf
  | h + 1 => .fork 1 (perfect h) (perfect h)

def Shape.nodeCount : Shape → ℕ
  | .leaf => 1
  | .fork _ L R => 1 + L.nodeCount + R.nodeCount

def Shape.height : Shape → ℕ
  | .leaf => 0
  | .fork _ L R => 1 + max L.height R.height

def Shape.totalWeight : Shape → ℕ
  | .leaf => 0
  | .fork w L R => w + L.totalWeight + R.totalWeight

def Shape.positive : Shape → Prop
  | .leaf => True
  | .fork w L R => 1 ≤ w ∧ L.positive ∧ R.positive

def tableCells : Shape → ℕ → ℕ
  | .leaf, p => p + 1
  | .fork _ L R, p => (p + 1) + tableCells L p + tableCells R p

/-- Longest common prefix, the LCA operation on rooted node paths. -/
def commonPrefix : Path → Path → Path
  | x :: xs, y :: ys => if x = y then x :: commonPrefix xs ys else []
  | _, _ => []

def lcaImage (locate : α → Path) : Gene α → Path
  | .leaf a => locate a
  | .fork _ L R => commonPrefix (lcaImage locate L) (lcaImage locate R)

def lcaCost (locate : α → Path) : Gene α → ℕ
  | .leaf _ => 0
  | .fork w L R => lcaCost locate L + lcaCost locate R +
      if lcaImage locate (.fork w L R) = lcaImage locate L ∨
         lcaImage locate (.fork w L R) = lcaImage locate R then w else 0

def LCAAchievable (a : α) (bs : List α) (T : Shape) : Set ℕ :=
  {c | ∃ S : Species α, Target S bs a ∧
    ∃ locate : α → Path,
      (∀ x ∈ bs ++ [a], LeafAt S (locate x) x) ∧
      lcaCost locate (pad bs (clone a T)) = c}

end ClonalMDMT

namespace ClonalMDMTChallenge
open ClonalMDMT

/-- Lemma 2.1: leaf normalization. -/
theorem normalize {S : Species α} {G : Gene α} {p : Path}
    (M : WeakPlacement S G p) :
    ∃ q, ∃ N : Placement S G q, Prefix p q ∧ N.cost ≤ M.cost := by
  sorry

/-- Lemma 2.2(a): binary path capacity. -/
theorem leaf_path_bound {S : Species α} {p : Path} {a : α} (h : LeafAt S p a) :
    p.length + 1 ≤ S.leaves.length := by
  sorry

/-- Lemma 2.2(b): extraction from every placement. -/
theorem spine_plan {S : Species α} (hu : S.unique) {a : α} {A : Path}
    (ha : LeafAt S A a) (bs : List α) (T : Shape) {p : Path}
    (M : Placement S (pad bs (clone a T)) p) :
    ∃ k ≤ bs.length, ∃ P : Plan T,
      p.length + (bs.length - k) + P.height ≤ A.length ∧ M.cost = k + P.cost := by
  sorry

/-- Lemma 3.1: recurrence lower bound. -/
theorem dp_lower {T : Shape} (P : Plan T) {k : ℕ} (hh : P.height ≤ k) :
    dp T k ≤ P.cost := by
  sorry

/-- Lemma 3.1: recurrence attainment. -/
theorem dp_attained (T : Shape) (k : ℕ) :
    ∃ P : Plan T, P.height ≤ k ∧ P.cost = dp T k := by
  sorry

/-- Proposition 3.3: table size. -/
theorem table_cells (T : Shape) (p : ℕ) :
    tableCells T p = (p + 1) * T.nodeCount := by
  sorry

/-- Theorem 3.2: canonical attainment. -/
theorem canonical_attains {a : α} {bs : List α} (hn : (bs ++ [a]).Nodup)
    (T : Shape) :
    ∃ r, ∃ M : Placement (caterpillar bs a) (pad bs (clone a T)) r,
      M.cost = optimum T bs.length := by
  sorry

/-- Theorem 3.2: optimization over all species trees. -/
theorem mdmt_exact {a : α} {bs : List α} (hn : (bs ++ [a]).Nodup) (T : Shape) :
    IsLeast (Achievable a bs T) (optimum T bs.length) := by
  sorry

/-- Corollary 3.4: arbitrary positive-weight shapes. -/
theorem height_saturation {a : α} {bs : List α} (hn : (bs ++ [a]).Nodup)
    (T : Shape) (hp : T.positive) (hh : T.height ≤ bs.length) :
    IsLeast (Achievable a bs T) T.height := by
  sorry

/-- Theorem 4.1: clonal recurrence closed form. -/
theorem dp_perfect (h k : ℕ) : dp (perfect h) k = 2 ^ (h - k) - 1 := by
  sorry

/-- Theorem 4.1: two-parameter optimum. -/
theorem optimum_perfect (h p : ℕ) :
    optimum (perfect h) p = min p h + (2 ^ (h - p) - 1) := by
  sorry

/-- Theorem 4.2: exact LCA optimum. -/
theorem lca_exact {a : α} {bs : List α} (hn : (bs ++ [a]).Nodup) (T : Shape) :
    IsLeast (LCAAchievable a bs T) T.totalWeight := by
  sorry

/-- Corollary 4.3: perfect LCA value. -/
theorem perfect_lca {a : α} {bs : List α} (hn : (bs ++ [a]).Nodup) (h : ℕ) :
    IsLeast (LCAAchievable a bs (perfect h)) (2 ^ h - 1) := by
  sorry

/-- Corollary 4.3: separation at p=h. -/
theorem exponential_separation {a : α} {bs : List α} (hn : (bs ++ [a]).Nodup)
    (h : ℕ) (hlen : bs.length = h) :
    IsLeast (Achievable a bs (perfect h)) h ∧
      IsLeast (LCAAchievable a bs (perfect h)) (2 ^ h - 1) := by
  sorry

end ClonalMDMTChallenge
