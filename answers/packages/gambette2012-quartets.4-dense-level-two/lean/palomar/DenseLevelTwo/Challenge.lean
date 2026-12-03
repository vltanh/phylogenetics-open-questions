module

public import Mathlib

@[expose] public section

namespace DenseLevelTwoChallenge

abbrev Quartet (A : Type*) := Finset (Finset A)

def pairing {A : Type*} [DecidableEq A] (a b c d : A) : Quartet A :=
  {{a, b}, {c, d}}

def support {A : Type*} [DecidableEq A] (q : Quartet A) : Finset A :=
  q.biUnion id

def dense {A : Type*} [DecidableEq A] (Q : Set (Quartet A)) : Prop :=
  ∀ s : Finset A, s.card = 4 → ∃ q ∈ Q, support q = s

def steps {V : Type*} (adj : V → V → Prop) : List V → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => adj x y ∧ steps adj (y :: rest)

def path {V : Type*} (adj : V → V → Prop) (x y : V) (vs : List V) : Prop :=
  vs.Nodup ∧ vs.head? = some x ∧ vs.getLast? = some y ∧ steps adj vs

def displays {A V : Type*} [DecidableEq A]
    (adj : V → V → Prop) (tag : A → V) (q : Quartet A) : Prop :=
  ∃ a b c d : A, [a, b, c, d].Nodup ∧ q = pairing a b c d ∧
    ∃ u v : List V, path adj (tag a) (tag b) u ∧ path adj (tag c) (tag d) v ∧
      ∀ x, x ∈ u → x ∉ v

abbrev PolePorts (A : Type*) := Bool ⊕ A

def armWalk {A : Type*} (xs : List A) : List (PolePorts A) :=
  [Sum.inl false] ++ xs.map Sum.inr ++ [Sum.inl true]

def adjacentIn {V : Type*} (x y : V) (vs : List V) : Prop :=
  ∃ left right : List V, vs = left ++ x :: y :: right

def thetaAdj {A : Type*} (arms : Fin 3 → List A) (x y : PolePorts A) : Prop :=
  ∃ i, adjacentIn x y (armWalk (arms i)) ∨ adjacentIn y x (armWalk (arms i))

def thetaDisplays {A : Type*} [DecidableEq A]
    (arms : Fin 3 → List A) (q : Quartet A) : Prop :=
  displays (thetaAdj arms) Sum.inr q

def threeArms {A : Type*} [DecidableEq A] (arms : Fin 3 → List A) (q : Quartet A) : Prop :=
  ∀ i, ∃ t ∈ support q, t ∈ arms i

def noncrossing {A : Type*} [DecidableEq A]
    (cycle : List A) (q : Quartet A) : Prop :=
  ∃ a b c d : A, cycle.filter (fun x => decide (x ∈ support q)) = [a,b,c,d] ∧
    q ≠ pairing a c b d

structure Network (A : Type*) where
  vertexCount : ℕ
  edgeCount : ℕ
  ends : Fin edgeCount → Fin vertexCount × Fin vertexCount
  leaves : A ↪ Fin vertexCount

namespace Network

variable {A : Type*} (N : Network A)

def joins (e : Fin N.edgeCount) (x y : Fin N.vertexCount) : Prop :=
  N.ends e = (x,y) ∨ N.ends e = (y,x)

def edgeAdj (x y : Fin N.vertexCount) : Prop := ∃ e, N.joins e x y

def without (e : Fin N.edgeCount) (x y : Fin N.vertexCount) : Prop :=
  ∃ f, f ≠ e ∧ N.joins f x y

def bridge (e : Fin N.edgeCount) : Prop :=
  ¬ Relation.ReflTransGen (N.without e) (N.ends e).1 (N.ends e).2

def internalAdj (x y : Fin N.vertexCount) : Prop :=
  ∃ e, ¬N.bridge e ∧ N.joins e x y

def blob (v : Fin N.vertexCount) : Set (Fin N.vertexCount) :=
  {w | Relation.ReflTransGen N.internalAdj v w}

noncomputable def degree (v : Fin N.vertexCount) : ℕ := by
  classical
  exact (Finset.univ.filter fun e : Fin N.edgeCount =>
    (N.ends e).1 = v ∨ (N.ends e).2 = v).card

noncomputable def blobVertices (v : Fin N.vertexCount) : Finset (Fin N.vertexCount) := by
  classical
  exact Finset.univ.filter fun w => w ∈ N.blob v

noncomputable def blobEdges (v : Fin N.vertexCount) : Finset (Fin N.edgeCount) := by
  classical
  exact Finset.univ.filter fun e =>
    (N.ends e).1 ∈ N.blob v ∧ (N.ends e).2 ∈ N.blob v

def levelTwo : Prop :=
  (∀ e : Fin N.edgeCount, (N.ends e).1 ≠ (N.ends e).2) ∧
  (∀ u v : Fin N.vertexCount, Relation.ReflTransGen N.edgeAdj u v) ∧
  (∀ v : Fin N.vertexCount, N.degree v = 1 ∨ N.degree v = 3) ∧
  (∀ v, N.degree v = 1 ↔ ∃ x : A, N.leaves x = v) ∧
  ∀ v, 1 < (N.blobVertices v).card →
    4 ≤ (N.blobVertices v).card ∧
    (N.blobEdges v).card + 1 ≤ (N.blobVertices v).card + 2

def simple : Prop :=
  ∀ e, N.bridge e → N.degree (N.ends e).1 = 1 ∨ N.degree (N.ends e).2 = 1

def displaysAll [DecidableEq A] (Q : Set (Quartet A)) : Prop :=
  ∀ q ∈ Q, displays N.edgeAdj N.leaves q

def traces : List (Fin N.vertexCount) → List (Fin N.edgeCount) → Prop
  | [_], [] => True
  | v :: w :: tail, e :: es => N.joins e v w ∧ N.traces (w :: tail) es
  | _, _ => False

structure Theta where
  left : Fin N.vertexCount
  right : Fin N.vertexCount
  distinct : left ≠ right
  arm : Fin 3 → List (Fin N.vertexCount)
  edges : Fin 3 → List (Fin N.edgeCount)
  paths : ∀ i, path N.edgeAdj left right (arm i) ∧ N.traces (arm i) (edges i)
  vertexIntersection : ∀ i j, i ≠ j → ∀ v ∈ arm i, v ∈ arm j → v = left ∨ v = right
  edgeDisjoint : ∀ i j, i ≠ j → ∀ e ∈ edges i, e ∉ edges j
  coverVertices : ∀ v, v ∈ N.blob left ↔ ∃ i, v ∈ arm i
  coverEdges : ∀ e, e ∈ N.blobEdges left ↔ ∃ i, e ∈ edges i

def enters (T : N.Theta) (v : Fin N.vertexCount) (a : A) : Prop :=
  ∃ e w, N.bridge e ∧ N.joins e v w ∧ v ∈ N.blob T.left ∧ w ∉ N.blob T.left ∧
    Relation.ReflTransGen (N.without e) w (N.leaves a)

end Network

abbrev Taxon (n : ℕ) := Fin 3 ⊕ (Fin n ⊕ Fin 3)

def left {n : ℕ} (i : Fin 3) : Taxon n := Sum.inl i
def right {n : ℕ} (i : Fin 3) : Taxon n := Sum.inr (Sum.inr i)
def vertex {n : ℕ} (v : Fin n) : Taxon n := Sum.inr (Sum.inl v)

def rank {n : ℕ} : Taxon n → ℕ
  | Sum.inl j => j.val
  | Sum.inr (Sum.inl x) => 3 + x.val
  | Sum.inr (Sum.inr j) => 3 + n + j.val

def orderedFillers (n : ℕ) : Set (Quartet (Taxon n)) :=
  {q | ∃ a b c d, rank a < rank b ∧ rank b < rank c ∧ rank c < rank d ∧
    q = pairing a b c d}

def anchors (n : ℕ) : Set (Quartet (Taxon n)) :=
  {q | thetaDisplays (fun i : Fin 3 => [left i, right i]) q}

def separateAnchors (n : ℕ) : Set (Quartet (Taxon n)) :=
  {q | ∃ (v : Fin n) (i j k : Fin 3) (a : Taxon n),
    i ≠ j ∧ i ≠ k ∧ j < k ∧ (a = left i ∨ a = right i) ∧
    q = pairing (vertex v) (left j) a (left k)}

def separateEdges {n : ℕ} (G : SimpleGraph (Fin n)) : Set (Quartet (Taxon n)) :=
  {q | ∃ (x y : Fin n) (i : Fin 3), G.Adj x y ∧
    q = pairing (left i) (vertex x) (right i) (vertex y)}

def reduce {n : ℕ} (G : SimpleGraph (Fin n)) : Set (Quartet (Taxon n)) :=
  anchors n ∪ separateAnchors n ∪ separateEdges G ∪ orderedFillers n

def threeColorable {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ c : Fin n → Fin 3, ∀ x y, G.Adj x y → c x ≠ c y


def anchorLabel (n : ℕ) (a : Fin 6) : Taxon n :=
  if h : a.val < 3 then left ⟨a.val, h⟩ else right ⟨a.val - 3, by omega⟩

def extraAnchorQuartets : List (Fin 6 × Fin 6 × Fin 6 × Fin 6) :=
  [(0,2,1,3), (0,2,1,4), (0,5,1,2), (0,3,1,4), (0,3,1,5),
   (0,4,1,5), (0,3,2,4), (0,3,2,5), (0,4,2,5), (0,4,3,5),
   (1,3,2,4), (1,5,2,3), (1,4,2,5), (1,5,3,4), (2,5,3,4)]

def thinnedAnchorProfile (n : ℕ) : Set (Quartet (Taxon n)) :=
  {q | (q ∈ orderedFillers n ∧ (∀ x : Fin n, vertex x ∉ support q)) ∨
    ∃ a b c d, (a,b,c,d) ∈ extraAnchorQuartets ∧
      q = pairing (anchorLabel n a) (anchorLabel n b) (anchorLabel n c) (anchorLabel n d)}

def thinnedSeparation (n : ℕ) : Set (Quartet (Taxon n)) :=
  {q | ∃ x : Fin n,
    q = pairing (vertex x) (left 1) (left 0) (left 2) ∨
    q = pairing (vertex x) (right 1) (right 0) (right 2)}

def reduceTwo {n : ℕ} (G : SimpleGraph (Fin n)) : Set (Quartet (Taxon n)) :=
  thinnedAnchorProfile n ∪ thinnedSeparation n ∪ separateEdges G ∪ orderedFillers n

noncomputable def cellSize {n : ℕ} (Q : Set (Quartet (Taxon n))) (S : Finset (Taxon n)) : ℕ := by
  classical
  exact (Finset.univ.filter fun q => q ∈ Q ∧ support q = S).card


/-- Lemma 2. The cyclic-order rule and the three-arm rule for four theta ports. -/
theorem thetaDisplay {A : Type*} [DecidableEq A]
    (arms : Fin 3 → List A)
    (hdisj : ∀ i j, i ≠ j → ∀ x ∈ arms i, x ∉ arms j)
    (hnodup : ∀ i, (arms i).Nodup) (a b c d : A)
    (hd : [a,b,c,d].Nodup)
    (hports : ∀ x ∈ [a,b,c,d], ∃ i, x ∈ arms i) :
    let q := pairing a b c d
    (threeArms arms q → thetaDisplays arms q) ∧
    (∀ i j : Fin 3, i ≠ j →
      (∀ x ∈ support q, x ∈ arms i ∨ x ∈ arms j) →
      (thetaDisplays arms q ↔ noncrossing (arms i ++ (arms j).reverse) q)) := by
  sorry

/-- Lemma 3. The six anchor leaves enter one theta in the three specified pairs. -/
theorem anchorForcing {n : ℕ} (N : Network (Taxon n))
    (hN : N.levelTwo) (hQ : N.displaysAll (anchors n)) :
    ∃ (T : N.Theta) (p : (Fin 3 × Bool) ↪ Fin N.vertexCount)
      (f : Equiv.Perm (Fin 3)),
      ∀ i, p (i, false) ∈ T.arm (f i) ∧ p (i, true) ∈ T.arm (f i) ∧
        N.enters T (p (i, false)) (left i) ∧ N.enters T (p (i, true)) (right i) := by
  sorry

/-- Theorem 1, reduction and density. The explicit input transform is polynomial
by enumeration of four-sets and graph edges, as shown in the manuscript. -/
theorem denseReduction {n : ℕ} (G : SimpleGraph (Fin n)) :
    dense (reduce G) ∧
    (threeColorable G ↔ ∃ N : Network (Taxon n), N.levelTwo ∧ N.displaysAll (reduce G)) ∧
    (threeColorable G ↔
      ∃ N : Network (Taxon n), N.levelTwo ∧ N.simple ∧ N.displaysAll (reduce G)) := by
  sorry

/-- Theorem 1, certificate bound for the general and simple witness classes. -/
theorem smallCertificate :
    ∃ C : ℕ, ∀ (n : ℕ) (Q : Set (Quartet (Fin n))) (simpleOnly : Bool), 4 ≤ n →
      (∃ N : Network (Fin n), N.levelTwo ∧ (simpleOnly = true → N.simple) ∧ N.displaysAll Q) →
      ∃ N : Network (Fin n), N.levelTwo ∧ (simpleOnly = true → N.simple) ∧ N.displaysAll Q ∧
        N.vertexCount + N.edgeCount ≤ C * n := by
  sorry


/-- Section 4. The smaller anchor table still forces the three specified pairs. -/
theorem thinnedAnchorForcing {n : ℕ} (N : Network (Taxon n))
    (hN : N.levelTwo) (hQ : N.displaysAll (thinnedAnchorProfile n)) :
    ∃ (T : N.Theta) (p : (Fin 3 × Bool) ↪ Fin N.vertexCount)
      (f : Equiv.Perm (Fin 3)),
      ∀ i, p (i, false) ∈ T.arm (f i) ∧ p (i, true) ∈ T.arm (f i) ∧
        N.enters T (p (i, false)) (left i) ∧ N.enters T (p (i, true)) (right i) := by
  sorry

/-- Theorem 1 with at most two resolutions in each input cell. -/
theorem denseReductionTwo {n : ℕ} (G : SimpleGraph (Fin n)) :
    dense (reduceTwo G) ∧
    (∀ S : Finset (Taxon n), S.card = 4 → cellSize (reduceTwo G) S ≤ 2) ∧
    (threeColorable G ↔ ∃ N : Network (Taxon n), N.levelTwo ∧ N.displaysAll (reduceTwo G)) ∧
    (threeColorable G ↔
      ∃ N : Network (Taxon n), N.levelTwo ∧ N.simple ∧ N.displaysAll (reduceTwo G)) := by
  sorry

end DenseLevelTwoChallenge
