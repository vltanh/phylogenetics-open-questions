module
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Max
public import Mathlib.Logic.Relation
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
@[expose] public section

namespace ArityThreshold

structure Net (n : ℕ) where
  size : ℕ
  root : Fin size
  leaf : Fin n → Fin size
  edge : Fin size → Fin size → Prop

abbrev Reach {V : Type} (e : V → V → Prop) := Relation.ReflTransGen e

noncomputable def deg {s : ℕ} (p : Fin s → Prop) : ℕ :=
  by classical exact (Finset.univ.filter p).card

def dominates {n : ℕ} (M : Net n) (v w : Fin M.size) : Prop :=
  v = M.root ∨ v = w ∨ ¬ Reach (fun a b => M.edge a b ∧ a ≠ v ∧ b ≠ v) M.root w

/-- The root is the lowest stable ancestor of all labels. -/
def Net.Valid {n : ℕ} (M : Net n) : Prop :=
  Function.Injective M.leaf ∧
  (∀ v, Reach M.edge M.root v ∧ ¬ Relation.TransGen M.edge v v) ∧
  deg (M.edge · M.root) = 0 ∧ 2 ≤ deg (M.edge M.root) ∧
  (∀ x, deg (M.edge · (M.leaf x)) = 1 ∧ deg (M.edge (M.leaf x)) = 0) ∧
  (∀ v, v ≠ M.root → (∀ x, M.leaf x ≠ v) →
    (deg (M.edge · v) = 1 ∧ 2 ≤ deg (M.edge v)) ∨
    (deg (M.edge · v) = 2 ∧ deg (M.edge v) = 1)) ∧
  (∀ v, (∀ x, dominates M v (M.leaf x)) → v = M.root)

def Net.Binary {n : ℕ} (M : Net n) : Prop := M.Valid ∧ ∀ v, deg (M.edge v) ≤ 2

/-- The induced undirected graph on S is connected even after deletion of
any one vertex. Only sets of at least three vertices matter for nontrivial blocks. -/
def Net.LevelOne {n : ℕ} (M : Net n) : Prop :=
  (∀ v w, M.edge v w → 1 < deg (M.edge · v) → deg (M.edge · w) ≤ 1) ∧
  ∀ S : Finset (Fin M.size), 3 ≤ S.card →
    (∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, v ≠ u → w ≠ u →
      Reach (fun a b => a ∈ S ∧ b ∈ S ∧ a ≠ u ∧ b ≠ u ∧ (M.edge a b ∨ M.edge b a)) v w) →
    ∀ v ∈ S, ∀ w ∈ S, 1 < deg (M.edge · v) → 1 < deg (M.edge · w) → v = w

/-- Witnesses of isomorphism lift the given taxon permutation to vertices. -/
def Lift {n : ℕ} (M N : Net n) (p : Equiv.Perm (Fin n)) : Prop :=
  ∃ f : Fin M.size ≃ Fin N.size, f M.root = N.root ∧
    (∀ x, f (M.leaf x) = N.leaf (p x)) ∧ (∀ u v, M.edge u v ↔ N.edge (f u) (f v))

abbrev Edges (k : ℕ) := Fin k → Fin k → Prop

/-- Suppress a unary internal vertex. Boolean incidence automatically
coalesces the shortcut with an already present parallel arc. -/
def suppress {k : ℕ} (E F : Edges k) : Prop :=
  ∃ p v q, p ≠ v ∧ v ≠ q ∧ p ≠ q ∧
    (∀ u, E u v ↔ u = p) ∧ (∀ w, E v w ↔ w = q) ∧
    (∀ a b, F a b ↔ a ≠ v ∧ b ≠ v ∧ (E a b ∨ (a = p ∧ b = q)))

def Net.AtMostTwo {n : ℕ} (M : Net n) : Prop :=
  ∀ S : Finset (Fin M.size), 3 ≤ S.card →
    (∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, v ≠ u → w ≠ u →
      Reach (fun a b => a ∈ S ∧ b ∈ S ∧ a ≠ u ∧ b ≠ u ∧ (M.edge a b ∨ M.edge b a)) v w) →
    deg (fun v => v ∈ S ∧ 1 < deg (M.edge · v)) ≤ 2

/-- Generalization of pair restriction in van Iersel et al., §2.3. Numbered
taxa of the induced k-net are identified by an injection into the n labels. -/
def Subnet {n k : ℕ} (M : Net n) (e : Fin k ↪ Fin n) (T : Net k) : Prop :=
  ∃ s F, (∀ i, dominates M s (M.leaf (e i))) ∧
    (∀ v, (∀ i, dominates M v (M.leaf (e i))) → Reach M.edge v s) ∧
    Reach suppress (fun a b => Reach M.edge s a ∧ M.edge a b ∧
      ∃ i, Reach M.edge b (M.leaf (e i))) F ∧
    ∃ f : Fin T.size ↪ Fin M.size, f T.root = s ∧
      (∀ i, f (T.leaf i) = M.leaf (e i)) ∧
      (∀ a b, F a b ↔ ∃ v w, a = f v ∧ b = f w ∧ T.edge v w)

def template (i : Fin 3) : Net 3 where
  size := 7
  root := 0
  leaf := ![2,5,6]
  edge := fun a b =>
    (a,b) ∈ ([(1,2),(0,3),(4,1)] : List (Fin 7 × Fin 7)) ∨
    (i = 2 ∧ (a,b) ∈ ([(0,4),(3,1),(3,5),(4,6)] : List (Fin 7 × Fin 7))) ∨
    (i ≠ 2 ∧ (a,b) ∈ ([(0,1),(3,4)] : List (Fin 7 × Fin 7))) ∨
    (i = 0 ∧ (a,b) ∈ ([(3,5),(4,6)] : List (Fin 7 × Fin 7))) ∨
    (i = 1 ∧ (a,b) ∈ ([(3,6),(4,5)] : List (Fin 7 × Fin 7)))

def exceptional (A B : Net 3) : Prop :=
  ∃ i j, i ≠ j ∧ Lift A (template i) (Equiv.refl _) ∧ Lift B (template j) (Equiv.refl _)

def fits {n k : ℕ} (P : Net n → Prop) (e f : Fin k ↪ Fin n) (A B : Net k) : Prop :=
  ∃ M : Net n, M.Binary ∧ P M ∧ Subnet M e A ∧ Subnet M f B

open Finset Relation
open scoped Classical
noncomputable section

variable {s : ℕ}

def DAG (E : Edges s) := ∀ v, ¬ TransGen E v v

def Free (E : Edges s) (z a b : Fin s) :=
  a ≠ z ∧ b ≠ z ∧ Reach (fun i j => E i j ∧ i ≠ z ∧ j ≠ z) a b

def Hit (E : Edges s) (a b z : Fin s) := ¬ Free E z a b

def Live (E : Edges s) (v : Fin s) := (∃ p, E p v) ∨ ∃ q, E v q

/-- A rooted, recoverable acyclic network in which each internal vertex
branches or has multiple parents. -/
def Reduced {n : ℕ} (M : Net n) : Prop :=
  (∀ a, Reach M.edge M.root a) ∧ DAG M.edge ∧
  (∀ x v, ¬ M.edge (M.leaf x) v) ∧
  (∀ v, ∃ x, Reach M.edge v (M.leaf x)) ∧
  (∀ v, (∀ x, M.leaf x ≠ v) →
    (∃ p q, M.edge v p ∧ M.edge v q ∧ p ≠ q) ∨
    (∃ p q, M.edge p v ∧ M.edge q v ∧ p ≠ q)) ∧
  (∀ v, (∀ x, Hit M.edge M.root (M.leaf x) v) → v = M.root)

def hull {n : ℕ} (M : Net n) (X : Finset (Fin n)) (t : Fin M.size) : Edges M.size :=
  fun a b => Reach M.edge t a ∧ M.edge a b ∧ ∃ i ∈ X, Reach M.edge b (M.leaf i)

def Seen {n : ℕ} (M : Net n) (X : Finset (Fin n)) (v : Fin M.size) :=
  ∀ t, (∀ i ∈ X, Hit M.edge M.root (M.leaf i) t) →
    ∀ F, Reach suppress (hull M X t) F → Live F v

def Deck {n k : ℕ} (M : Net n) (T : Finset (Fin n) → Net k) : Prop :=
  ∀ X ∈ (univ : Finset (Fin n)).powersetCard k,
    ∃ e : Fin k ↪ Fin n, X = univ.image e ∧ Subnet M e (T X)

def bound {n k : ℕ} (T : Finset (Fin n) → Net k) :=
  n + (∑ X ∈ univ.powersetCard k, ((T X).size-k)) / (n-2).choose (k-2)

def candidates (n L : ℕ) : Finset (Net n) :=
  (range (L+1)).biUnion fun s =>
    (univ : Finset (Fin s × (Fin n → Fin s) × Finset (Fin s × Fin s))).image fun w =>
      ⟨s,w.1,w.2.1,fun a b => (a,b) ∈ w.2.2⟩

def Realizes {n k : ℕ} (M : Net n) (e : Finset (Fin n) → (Fin k ↪ Fin n))
    (T : Finset (Fin n) → Net k) :=
  Reduced M ∧ Function.Injective M.leaf ∧ (∀ i, deg (M.edge · (M.leaf i)) = 1) ∧
  ∀ X ∈ univ.powersetCard k, X = univ.image (e X) ∧ Subnet M (e X) (T X)

def fibre {n k : ℕ} (e : Finset (Fin n) → (Fin k ↪ Fin n))
    (T : Finset (Fin n) → Net k) :=
  (candidates n (bound T)).filter fun M => Realizes M e T

def Step {n : ℕ} (M : Net n) (S : Finset (Fin M.size)) (u : Fin M.size) :
    Edges M.size :=
  fun a b => a ∈ S ∧ b ∈ S ∧ a ≠ u ∧ b ≠ u ∧ (M.edge a b ∨ M.edge b a)

def Block {n : ℕ} (M : Net n) (S : Finset (Fin M.size)) :=
  3 ≤ S.card ∧ ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, v ≠ u → w ≠ u → Reach (Step M S u) v w

def Capacity {n : ℕ} (M : Net n) (k : ℕ) :=
  ∀ S, Block M S → deg (fun v => v ∈ S ∧ 1 < deg (M.edge · v)) ≤ k

def Forced {n d : ℕ} (M : Net n) (R : Fin d → Fin d → Prop) :=
  ∃ r : Fin d ↪ Fin M.size, (∀ i, 1 < deg (M.edge · (r i))) ∧
    (∀ i, ∃ S, Block M S ∧ r i ∈ S) ∧
    ∀ i j, R i j → ∃ S T, Block M S ∧ Block M T ∧
      r i ∈ S ∧ r j ∈ T ∧ ∃ z ∈ S, z ∈ T

def Assigned {n d : ℕ} (M : Net n) (R : Fin d → Fin d → Prop) (base : ℕ) :=
  ∀ S, Block M S →
    let A := univ.filter fun v => v ∈ S ∧ 1 < deg (M.edge · v)
    A.card ≤ base ∨ ∃ i, ∃ f : Fin M.size → Fin d,
      (∀ v ∈ A, Reach R i (f v)) ∧ Set.InjOn f A

def width {d : ℕ} (R : Fin d → Fin d → Prop) (base : ℕ) :=
  max base (univ.sup fun i => (univ.filter (Reach R i)).card)

def clear {d : ℕ} (R : Fin d → Fin d → Prop) := ∀ i j, R i j → i = j

def linked {d : ℕ} (R : Fin d → Fin d → Prop) := ∀ i j, Reach R i j

/-- The binet index is zero for the tree and nonzero for a directed gall.
The extension indices order forks, bottom triangles, side triangles and the
remaining operations (crossing a fork or adding a side exit). -/
def codeLevel (c i j : ℕ) :=
  if c ≠ 0 then 1 else
  if i < 3 ∧ j < 3 then 0 else
  if 9 ≤ i ∧ 9 ≤ j ∧ i ≠ j then 2 else 1

def histogram (level : ℕ) :=
  ((List.range 432).filter fun n => decide (codeLevel (n/144) (n/12%12) (n%12) = level)).length

def twoRequests (cross : Prop) (i j : Fin 2) := cross ∧ i ≠ j

def PairData {n k : ℕ} (e f : Fin k ↪ Fin n) (A B : Net k) (cross : Prop) :=
  (∃ M : Net n, M.Binary ∧ Subnet M e A ∧ Subnet M f B ∧
    (∀ v w, M.edge v w → 1 < deg (M.edge · v) → deg (M.edge · w) ≤ 1) ∧
    Assigned M (twoRequests cross) 1) ∧
  (cross → ∀ M : Net n, M.Binary → Subnet M e A → Subnet M f B →
    Forced M (twoRequests cross))

def joins {n : ℕ} (M : Net n) := univ.filter fun v => 1 < deg (M.edge · v)

end
end ArityThreshold

namespace ArityThresholdChallenge
open ArityThreshold Finset Relation
open scoped Classical

theorem vertex_visible {n : ℕ} (M : Net n) (m : Reduced M) (v : Fin M.size)
    (int : ∀ i, M.leaf i ≠ v) :
    ∃ x y : Fin n, ∀ X : Finset (Fin n), x ∈ X → y ∈ X → Seen M X v := by
  sorry

theorem deck_bound {n k : ℕ} (M : Net n) (T : Finset (Fin n) → Net k)
    (m : Reduced M) (d : Deck M T) (hk : 2 ≤ k) (kn : k ≤ n)
    (l : Function.Injective M.leaf)
    (lt : ∀ X ∈ univ.powersetCard k, Function.Injective (T X).leaf) :
    (M.size-n) * (n-2).choose (k-2) ≤ ∑ X ∈ univ.powersetCard k, ((T X).size-k) := by
  sorry

theorem fibre_exact {n k : ℕ} (e : Finset (Fin n) → (Fin k ↪ Fin n))
    (T : Finset (Fin n) → Net k) (hk : 2 ≤ k) (kn : k ≤ n)
    (lt : ∀ X ∈ univ.powersetCard k, Function.Injective (T X).leaf) (M : Net n) :
    M ∈ fibre e T ↔ Realizes M e T := by
  sorry

theorem property_range {n k : ℕ} (e : Finset (Fin n) → (Fin k ↪ Fin n))
    (T : Finset (Fin n) → Net k) (hk : 2 ≤ k) (kn : k ≤ n)
    (lt : ∀ X ∈ univ.powersetCard k, Function.Injective (T X).leaf)
    (f : Net n → ℕ) (v : ℕ) :
    v ∈ (fibre e T).image f ↔ ∃ M, Realizes M e T ∧ f M = v := by
  sorry

theorem vertex_cap {n k : ℕ} (M : Net n) (T : Finset (Fin n) → Net k)
    (m : M.Binary) (d : Deck M T) (hk : 2 ≤ k) (kn : k ≤ n)
    (lt : ∀ X ∈ univ.powersetCard k, (T X).Binary) :
    M.size ≤ bound T := by
  sorry

theorem block_bound {n d k : ℕ} (M : Net n) (m : M.Binary) (cap : Capacity M k)
    (R : Fin d → Fin d → Prop) (r : Fin d ↪ Fin M.size)
    (ret : ∀ i, 1 < deg (M.edge · (r i)))
    (witness : ∀ i, ∃ S, Block M S ∧ r i ∈ S)
    (touch : ∀ i j, R i j → ∃ S T, Block M S ∧ Block M T ∧
      r i ∈ S ∧ r j ∈ T ∧ ∃ z ∈ S, z ∈ T) (i : Fin d) :
    (univ.filter (Reach R i)).card ≤ k := by
  sorry

theorem assembly_optimum {n d k : ℕ} (R : Fin d → Fin d → Prop) (base : ℕ)
    (display : Net n → Prop)
    (floor : ∀ M, M.Binary → display M → ∀ j, Capacity M j → base ≤ j)
    (force : ∀ M, M.Binary → display M → Forced M R)
    (build : ∃ M, M.Binary ∧ display M ∧ Assigned M R base) :
    (∃ M, M.Binary ∧ display M ∧ Capacity M k) ↔ width R base ≤ k := by
  sorry

theorem no_transfer {n : ℕ} (M : Net n) (m : M.Binary) (a b : Fin M.size)
    (ne : a ≠ b) (ra : 1 < deg (M.edge · a)) (rb : 1 < deg (M.edge · b))
    (S T : Finset (Fin M.size)) (u : Block M S) (v : Block M T)
    (ha : a ∈ S) (hb : b ∈ T) (touch : ∃ z ∈ S, z ∈ T) :
    ¬ M.LevelOne := by
  sorry

theorem local_test {d : ℕ} (R : Fin d → Fin d → Prop) (base : ℕ) (hle : base ≤ 1) :
    width R base ≤ 1 ↔ clear R := by
  sorry

theorem all_linked {d : ℕ} (R : Fin d → Fin d → Prop) (h : linked R)
    (pos : 1 ≤ d) : width R 1 = d := by
  sorry

theorem extension_counts : histogram 0 = 9 ∧ histogram 1 = 417 ∧ histogram 2 = 6 := by
  sorry

theorem exceptional_codes (c i j : ℕ) :
    codeLevel c i j = 2 ↔ c = 0 ∧ 9 ≤ i ∧ 9 ≤ j ∧ i ≠ j := by
  sorry

theorem core_maximum {m t f : ℕ} (hm : 2 ≤ m) (ht : t ≤ 2*m-1) (hf : f ≤ m-2) :
    t.choose 2 + 2*f ≤ 2*m^2-m-3 := by
  sorry

theorem transfer_from_data {n k : ℕ} (e f : Fin k ↪ Fin n) (A B : Net k)
    (cross : Prop) (data : PairData e f A B cross) :
    fits Net.AtMostTwo e f A B ∧ (fits Net.LevelOne e f A B ↔ ¬ cross) := by
  sorry

theorem obstruction_from_data {k : ℕ} (e f : Fin k ↪ Fin (k+1)) (A B : Net k)
    (diff : Set.range e ≠ Set.range f) (ha : A.Binary ∧ A.LevelOne)
    (hb : B.Binary ∧ B.LevelOne) (data : PairData e f A B True) :
    ∃ (e f : Fin k ↪ Fin (k+1)) (A B : Net k),
      Set.range e ≠ Set.range f ∧ A.Binary ∧ A.LevelOne ∧ B.Binary ∧ B.LevelOne ∧
      fits Net.AtMostTwo e f A B ∧ ¬ fits Net.LevelOne e f A B := by
  sorry

theorem cover_bound {n k L : ℕ} (M : Net n) (T : Finset (Fin n) → Net k)
    (m : Reduced M) (l : Function.Injective M.leaf)
    (B : Finset (Finset (Fin n))) (w : Finset (Fin n) → ℕ)
    (cover : ∀ x y : Fin n, L ≤ ∑ X ∈ B, if x ∈ X ∧ y ∈ X then w X else 0)
    (sub : ∀ X ∈ B, ∃ e : Fin k ↪ Fin n, X = univ.image e ∧ Subnet M e (T X))
    (lt : ∀ X ∈ B, Function.Injective (T X).leaf) :
    (M.size-n) * L ≤ ∑ X ∈ B, ((T X).size-k)*w X := by
  sorry

theorem determines_iff {n k : ℕ} (e : Finset (Fin n) → (Fin k ↪ Fin n))
    (T : Finset (Fin n) → Net k) (hk : 2 ≤ k) (kn : k ≤ n)
    (lt : ∀ X ∈ univ.powersetCard k, Function.Injective (T X).leaf)
    (f : Net n → ℕ) (v : ℕ) :
    (fibre e T).image f = {v} ↔
    (∃ M, Realizes M e T) ∧ (∀ M, Realizes M e T → f M = v) := by
  sorry

theorem information_gain {n j k : ℕ}
    (e : Finset (Fin n) → (Fin k ↪ Fin n)) (T : Finset (Fin n) → Net k)
    (b : Finset (Fin n) → (Fin j ↪ Fin n)) (U : Finset (Fin n) → Net j)
    (hj : 2 ≤ j) (jk : j ≤ k) (kn : k ≤ n)
    (lt : ∀ X ∈ univ.powersetCard k, Function.Injective (T X).leaf)
    (lu : ∀ X ∈ univ.powersetCard j, Function.Injective (U X).leaf)
    (f : Net n → ℕ) (M : Net n) (t : Realizes M e T) (u : Realizes M b U) :
    ((fibre e T).image f = {f M} ∧ (fibre b U).image f ≠ {f M}) ↔
      (∀ N, Realizes N e T → f N = f M) ∧ (∃ N, Realizes N b U ∧ f N ≠ f M) := by
  sorry

theorem marked_bound {n k d : ℕ} (M : Net n) (C : Net k) (E F : Edges M.size)
    (f : Fin C.size ↪ Fin M.size) (sub : ∀ a b, E a b → M.edge a b)
    (h : Reach suppress E F) (keep : ∀ a b, C.edge a b → F (f a) (f b))
    (r : Fin d ↪ Fin M.size) (ret : ∀ i, r i ∈ joins M)
    (apart : ∀ i v, f v ≠ r i) :
    (joins C).card + d ≤ (joins M).card := by
  sorry

theorem restriction_joins {n k : ℕ} (M : Net n) (C : Net k) (e : Fin k ↪ Fin n)
    (h : Subnet M e C) : (joins C).card ≤ (joins M).card := by
  sorry

end ArityThresholdChallenge
