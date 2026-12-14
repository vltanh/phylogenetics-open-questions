module
public import Mathlib
@[expose] public section
-- BEGIN SHARED DEFINITIONS
namespace RankedDistance
open Finset
open scoped Classical BigOperators
noncomputable section

abbrev Cluster (n : ℕ) := Finset (Fin n)
abbrev Cover (n : ℕ) := Finset (Cluster n)
abbrev Chain (n : ℕ) := Fin n → Cover n

def merge {n : ℕ} (C : Cover n) (A B : Cluster n) : Cover n :=
  insert (A ∪ B) ((C.erase A).erase B)

def ternary {n : ℕ} (C : Cover n) (A B D : Cluster n) : Cover n :=
  insert (A ∪ B) (insert (B ∪ D) (((C.erase A).erase B).erase D))

def Step {n : ℕ} (C D : Cover n) : Prop :=
  (∃ A ∈ C, ∃ B ∈ C, A ≠ B ∧ D = merge C A B) ∨
  (∃ A ∈ C, ∃ B ∈ C, ∃ H ∈ C, A ≠ B ∧ B ≠ H ∧ A ≠ H ∧ D = ternary C A B H)

def valid {n : ℕ} (X : Chain n) : Prop :=
  (∀ i, i.val = 0 → X i = univ.image (fun a : Fin n => {a})) ∧
  (∀ i, i.val+1 = n → X i = {univ}) ∧
  ∀ i j : Fin n, j.val = i.val+1 → Step (X i) (X j)

def partition {n : ℕ} (C : Cover n) : Prop :=
  ∀ A ∈ C, ∀ B ∈ C, A ≠ B → Disjoint A B

def tree {n : ℕ} (X : Chain n) := valid X ∧ ∀ i, partition (X i)
def hamming {n : ℕ} (X Y : Chain n) := (univ.filter (fun i => X i ≠ Y i)).card

inductive Walk {n : ℕ} (allowed : Chain n → Prop) (X : Chain n) : ℕ → Chain n → Prop where
  | nil (h : allowed X) : Walk allowed X 0 X
  | snoc {k Y Z} (p : Walk allowed X k Y) (h : allowed Z)
      (adj : hamming Y Z = 1) : Walk allowed X (k+1) Z

def dist {n : ℕ} (allowed : Chain n → Prop) (X Y : Chain n) : ℕ :=
  sInf {k | Walk allowed X k Y}

def mixed {n : ℕ} (X Y : Chain n) : Prop :=
  ∀ i j : Fin n, j.val = i.val+1 → X i ≠ Y i → X j ≠ Y j →
    Step (X i) (Y j) ∨ Step (Y i) (X j)

/-- The ranks between two consecutive anchors have boundary words that are constant or one advance.
    A local trajectory checks only the transitions within this rank interval. -/
def tileChain (n p q : ℕ) := Fin (q+1-p) → Cover n
def tileOf {n : ℕ} (X : Chain n) (p q : ℕ) : tileChain n p q :=
  fun i => if h : p+i.val < n then X ⟨p+i.val,h⟩ else ∅

def tileValid {n p q : ℕ} (C : tileChain n p q) : Prop :=
  ∀ i j, j.val = i.val+1 → Step (C i) (C j)

def changes {m : ℕ} {α : Type} [DecidableEq α] (A B : Fin m → α) :=
  (univ.filter (fun i => A i ≠ B i)).card

def tileWalk {n p q : ℕ} (A B : tileChain n p q) (k : ℕ) : Prop :=
  ∃ W : Fin (k+1) → tileChain n p q,
    (∀ i, i.val = 0 → W i = A) ∧ (∀ i, i.val = k → W i = B) ∧
    (∀ i, tileValid (W i)) ∧
    ∀ i j, j.val = i.val+1 → changes (W i) (W j) = 1 ∧
      ∀ l, (l.val = 0 ∨ l.val = q-p) → W i l ≠ W j l →
        W i l = A l ∧ W j l = B l

def tiled {n : ℕ} (X Y : Chain n) (s : ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∃ a : Fin (m+1) → Fin n, StrictMono a ∧
    (∀ t, t.val = 0 → (a t).val = 0) ∧
    (∀ t, t.val = m → (a t).val+1 = n) ∧
    ∃ extra : Fin m → ℕ, (∑ i, extra i) ≤ s ∧
    ∀ i : Fin m, let p := (a i.castSucc).val
                  let q := (a i.succ).val
                  let A := tileOf X p q
                  let B := tileOf Y p q
                  q-p-1 ≤ s ∧ tileWalk A B (changes A B + extra i)

variable {n : ℕ}

def packed (C : Cover n) : Prop := partition C ∧ ∀ U ∈ C, U.Nonempty
def full (C : Cover n) : Prop := ∀ x, ∃ A ∈ C, x ∈ A
def proper (C : Cover n) : Prop := packed C ∧ full C

def uniform (C : Cover n) (U : Cluster n) : Prop :=
  ∀ A ∈ C, ∀ x ∈ A, ∀ y ∈ A, x ∈ U → y ∈ U

def levelAt (X : Chain n) (i : ℕ) : Cover n := if h : i < n then X ⟨i,h⟩ else {univ}

def combines (P Q C : Cover n) := proper C ∧ ∀ U, uniform C U ↔ uniform P U ∧ uniform Q U

def joint (P Q : Cover n) :=
  if e : ∃ C, combines P Q C then e.choose else ∅

def cost (P Q : Cover n) := n - (joint P Q).card

def table (X Y : Chain n) (i j : ℕ) := cost (levelAt X i) (levelAt Y j)

abbrev Grid := ℕ → ℕ → ℕ
def rise (M : Grid) (i j : ℕ) := M i j < M i (j+1)
def gap (n : ℕ) (M : Grid) (j k : ℕ) := ∃ i < n, rise M i j ∧ ¬rise M i k
def flaws (n : ℕ) (M : Grid) : ℕ :=
  ∑ j ∈ range (n-1), ∑ k ∈ range (n-1), if j < k ∧ gap n M j k then 1 else 0

end
end RankedDistance
-- END SHARED DEFINITIONS

namespace RankedDistanceChallenge
open Finset
open scoped Classical BigOperators
open RankedDistance

theorem exact_length {n : ℕ} (X Y : Chain n) (v : tree X) (w : tree Y) :
    Walk tree X (flaws n (table X Y)) Y ∧
    ∀ k, Walk valid X k Y → flaws n (table X Y) ≤ k := by
  sorry

theorem isometry {n : ℕ} (X Y : Chain n) (v : tree X) (w : tree Y) :
    dist valid X Y = dist tree X Y := by
  sorry

theorem exit_bound {n : ℕ} (X Y Z : Chain n) (v : tree X) (w : tree Y)
    (u : valid Z) (a : ¬tree Z) (h : hamming Y Z = 1) :
    dist valid Y X ≤ dist valid Z X := by
  sorry

theorem convex {n : ℕ} (X Y Z : Chain n) (v : tree X) (w : tree Y)
    (u : valid Z) (h : dist valid X Z + dist valid Z Y = dist valid X Y) : tree Z := by
  sorry

theorem shortest {n : ℕ} {X Y : Chain n} (v : valid X) (w : valid Y) :
    Walk valid X (dist valid X Y) Y := by
  sorry

theorem distance_distortion {n : ℕ} (hn : 2 ≤ n) (X Y : Chain n)
    (hx : tree X) (hy : tree Y) :
    dist valid X Y ≤ dist tree X Y ∧ dist tree X Y ≤ 4 * dist valid X Y := by
  sorry

theorem hamming_criterion {n : ℕ} (hn : 2 ≤ n) (X Y : Chain n)
    (hx : valid X) (hy : valid Y) :
    dist valid X Y = hamming X Y ↔ mixed X Y := by
  sorry

theorem forced_neighbors {n : ℕ} (L L' C R R' : Cover n)
    (hC : ¬ partition C) (hL : partition L) (hL' : partition L')
    (hR : partition R) (hR' : partition R')
    (left : Step L C) (left' : Step L' C) (right : Step C R) (right' : Step C R')
    (hne : ∀ U ∈ L, U.Nonempty) (hne' : ∀ U ∈ L', U.Nonempty) :
    L = L' ∧ R = R' := by
  sorry

theorem near_hamming {n : ℕ} (hn : 2 ≤ n) (X Y : Chain n) (hx : tree X) (hy : tree Y)
    (bound : dist valid X Y ≤ hamming X Y + 1 ∨ dist tree X Y ≤ hamming X Y + 2) :
    dist valid X Y = dist tree X Y := by
  sorry

theorem local_branching {n : ℕ} (C D : Cover n)
    (priv : ∀ A ∈ C, ∃ a ∈ A, ∀ H ∈ C, a ∈ H → H = A) :
    (Finset.univ.filter (fun M : Cover n => Step C M ∧ Step M D)).card ≤ 75 := by
  sorry

theorem excess_certificate {n : ℕ} (hn : 2 ≤ n) (X Y : Chain n)
    (hx : valid X) (hy : valid Y) (s : ℕ) :
    dist valid X Y ≤ hamming X Y + s ↔ tiled X Y s := by
  sorry

end RankedDistanceChallenge
