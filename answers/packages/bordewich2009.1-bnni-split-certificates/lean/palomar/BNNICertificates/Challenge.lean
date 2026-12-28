module
public import Mathlib.Data.List.Sort
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Pairwise
public import Mathlib.Data.List.Sublists
public import Mathlib.Data.List.Find
public import Mathlib.Data.List.Lattice
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.GCongr
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.Order.BigOperators.Group.List
@[expose] public noncomputable section
namespace BNNICertificates

abbrev Side := Finset ℕ
abbrev Topology := Finset Side
abbrev Matrix := ℕ → ℕ → ℝ

def «universe» (n : ℕ) : Side := Finset.range n

/-- Orient each internal split away from taxon 0. -/
def binary (n : ℕ) (T : Topology) : Prop :=
  3 ≤ n ∧ T.card = n - 3 ∧
  (∀ s ∈ T, s ⊆ «universe» n ∧ 0 ∉ s ∧ 2 ≤ s.card ∧ s.card ≤ n - 2) ∧
  ∀ s ∈ T, ∀ t ∈ T, s ⊆ t ∨ t ⊆ s ∨ Disjoint s t

def neighbor (n : ℕ) (W V : Topology) : Prop :=
  binary n W ∧ binary n V ∧ (W \ V).card = 1 ∧ (V \ W).card = 1

def cut (s : Side) (i j : ℕ) : ℝ :=
  if (i ∈ s ↔ j ∈ s) then 0 else 1

noncomputable def weight (W : Topology) (i j : ℕ) : ℝ :=
  1 / (2 : ℝ) ^ (1 + (W.filter (fun s => ¬ (i ∈ s ↔ j ∈ s))).card)

noncomputable def score (n : ℕ) (W : Topology) (D : Matrix) : ℝ :=
  ∑ i ∈ «universe» n, ∑ j ∈ («universe» n).filter (fun j => i < j),
    weight W i j * D i j

noncomputable def gain (n : ℕ) (W V : Topology) (D : Matrix) : ℝ :=
  score n W D - score n V D

noncomputable def trueDistance (T : Topology) (length : Side → ℝ)
    (pendant : ℕ → ℝ) : Matrix := fun i j =>
  if i = j then 0 else pendant i + pendant j + ∑ s ∈ T, length s * cut s i j

/-- Only the upper triangle is observed by the score. -/
def close (n : ℕ) (D D' : Matrix) (δ : ℝ) : Prop :=
  ∀ i ∈ «universe» n, ∀ j ∈ «universe» n, i < j → |D i j - D' i j| ≤ δ

def clusters (n : ℕ) (T W : Topology) : Topology :=
  let rest := («universe» n).erase 0
  insert rest ((T ∩ W) ∪ rest.image (fun i => ({i} : Side)))

noncomputable def children (C : Topology) (s : Side) : Topology := by
  classical
  exact C.filter (fun t => t ⊂ s ∧ ¬ ∃ u ∈ C, t ⊂ u ∧ u ⊂ s)

def widthAtMost (d n : ℕ) (T W : Topology) : Prop :=
  let C := clusters n T W
  ∀ s ∈ C, 2 ≤ s.card → 1 + (children C s).card ≤ d

def certificate (n : ℕ) (T W : Topology) (moves : List Topology) (margin : ℝ) : Prop :=
  moves ≠ [] ∧ (∀ V ∈ moves, neighbor n W V) ∧
  (∀ s ∈ T, 0 ≤ (moves.map (fun V => gain n W V (cut s))).sum) ∧
  margin * moves.length ≤ ∑ s ∈ T, (moves.map (fun V => gain n W V (cut s))).sum

def step (n : ℕ) (D : Matrix) (W V : Topology) : Prop :=
  neighbor n W V ∧ score n V D < score n W D

def terminal (n : ℕ) (D : Matrix) (W : Topology) : Prop :=
  ∀ V, ¬ step n D W V

open scoped Classical

def scaled (n : ℕ) (W : Topology) (s : Side) : ℤ :=
  ∑ i ∈ «universe» n, ∑ j ∈ («universe» n).filter (fun j => i < j),
    if i ∈ s ↔ j ∈ s then 0 else
      (2 : ℤ) ^ (n - (1 + (W.filter (fun t => ¬ (i ∈ t ↔ j ∈ t))).card))

def rawGain (n : ℕ) (W V : Topology) (s : Side) := scaled n W s - scaled n V s

def sumGain (n : ℕ) (W : Topology) (l : List Topology) (s : Side) :=
  (l.map (fun V => rawGain n W V s)).sum

def verifiedRow (n : ℕ) (T W : Topology) (l : List Topology) : Prop :=
  l ≠ [] ∧ (∀ V ∈ l, neighbor n W V) ∧
  (∀ s ∈ T, 0 ≤ sumGain n W l s) ∧
  (2:ℤ)^n * l.length ≤ 6 * ∑ s ∈ T, sumGain n W l s

def Table (d : ℕ) : Prop :=
  ∀ n ≤ d, ∀ T W, binary n T → binary n W → W ≠ T → Disjoint W T →
    ∃ l : List Topology, l.length ≤ 6 ∧ verifiedRow n T W l

def Admits (n : ℕ) (s : Side) : Prop :=
  s ⊆ «universe» n ∧ 0 ∉ s ∧ 2 ≤ s.card ∧ s.card ≤ n - 2

structure Ports (n k : ℕ) where
  block : ℕ → Side
  many : 3 ≤ k
  live : ∀ i ∈ «universe» k, (block i).Nonempty
  separate : ∀ i ∈ «universe» k, ∀ j ∈ «universe» k, i ≠ j → Disjoint (block i) (block j)
  union : («universe» k).biUnion block = «universe» n
  root : 0 ∈ block 0

namespace Ports
variable {n k : ℕ} (P : Ports n k)

def expand (s : Side) := s.biUnion P.block

def view (F : Topology) : Topology :=
  («universe» k).powerset.filter fun t => Admits k t ∧ P.expand t ∈ F

def side (i : ℕ) (t : Side) := if t ⊆ P.block i then t else «universe» n \ t
def Fr (i : ℕ) (t : Side) := P.side i t ⊆ P.block i
def fringe (F : Topology) (i : ℕ) := F.filter (P.Fr i)
def dirs (F : Topology) (i : ℕ) := (P.fringe F i).image (P.side i)
def inner (F : Topology) := (P.view F).image P.expand
def fringeAll (F : Topology) := («universe» k).biUnion (P.fringe F)
def Refines (F : Topology) := ∀ t ∈ F, t ∈ P.inner F ∨ t ∈ P.fringeAll F

def fill (F H : Topology) := H.image P.expand ∪ P.fringeAll F

end Ports

end BNNICertificates

namespace BNNICertificatesChallenge
open BNNICertificates

theorem pairAlternative (n : ℕ) (T W : Topology) (hT : binary n T) (hW : binary n W) :
    (∀ ℓ : Side → ℝ, (∀ s ∈ T, 0 < ℓ s) →
      ∃ V, step n (trueDistance T ℓ (fun _ => 0)) W V) ↔
    ∃ moves : List Topology, ∃ m : ℝ, 0 < m ∧ certificate n T W moves m := by
  sorry

theorem row_sum {n i : ℕ} {F : Topology} (h : binary n F) (hi : i ∈ «universe» n) :
    ∑ j ∈ («universe» n).erase i, weight F i j = 1 := by
  sorry

theorem checked_row (n : ℕ) (T W : Topology) (l : List Topology) :
    verifiedRow n T W l ↔ certificate n T W l (1/6) := by
  sorry

theorem finite_equivalence (d : ℕ) :
    Table d ↔ ∀ n ≤ d, ∀ T W, binary n T → binary n W → W ≠ T → Disjoint W T →
      ∃ l : List Topology, l.length ≤ 6 ∧ certificate n T W l (1/6) := by
  sorry

theorem checkedSmallCertificate (d n : ℕ) (test : Table d) (T W : Topology) (hn : n ≤ d)
    (hT : binary n T) (hW : binary n W) (hne : W ≠ T) (hd : Disjoint W T) :
    ∃ moves : List Topology, moves.length ≤ 6 ∧ certificate n T W moves (1 / 6) := by
  sorry

theorem stable {n : ℕ} {F G : Topology} (h : neighbor n F G) {D E : Matrix} {δ : ℝ} (he : close n D E δ) :
    gain n F G D - gain n F G E ≤ δ := by
  sorry

theorem preserveSplit (n : ℕ) (T W V : Topology) (D : Matrix) (ℓ : Side → ℝ)
    (p : ℕ → ℝ) (μ δ : ℝ) (hT : binary n T) (hm : 0 < μ)
    (hl : ∀ s ∈ T, μ ≤ ℓ s) (herr : close n D (trueDistance T ℓ p) δ)
    (hδ : δ < μ / 2) (hs : step n D W V) : W ∩ T ⊆ V := by
  sorry

theorem disagreement (n d : ℕ) (T W : Topology) (hT : binary n T) (hW : binary n W)
    (hne : W ≠ T) (hw : widthAtMost d n T W) :
    ∃ k ≤ d, ∃ P : Ports n k, P.Refines W ∧ P.Refines T ∧
      P.view W ≠ P.view T ∧ Disjoint (P.view W) (P.view T) := by
  sorry

theorem any_width (n : ℕ) (T W : Topology) (hT : binary n T) (hW : binary n W) :
    widthAtMost n n T W := by
  sorry

theorem lift_move {n k : ℕ} (P : Ports n k) {F H : Topology} (h : binary n F) (a : P.Refines F) (v : neighbor k (P.view F) H) :
    neighbor n F (P.fill F H) := by
  sorry

theorem exact_lift {n k : ℕ} (P : Ports n k) {F H : Topology} {G : Topology} (h : binary n F) (a : P.Refines F) (v : neighbor k (P.view F) H)
    (u : binary n G) (b : P.Refines G) (ℓ : Side → ℝ) (p : ℕ → ℝ) :
    gain n F (P.fill F H) (trueDistance G ℓ p) =
      gain k (P.view F) H (trueDistance (P.view G) (ℓ ∘ P.expand) (fun _ => 0)) := by
  sorry

theorem certificate_move (n : ℕ) (T W : Topology) (l : List Topology) (m μ : ℝ)
    (h : certificate n T W l m) (hμ : 0 ≤ μ) (ℓ : Side → ℝ) (hl : ∀ s ∈ T, μ ≤ ℓ s) :
    ∃ V ∈ l, μ*m ≤ gain n W V (trueDistance T ℓ (fun _ => 0)) := by
  sorry

theorem descent_from_table (d : ℕ) (test : Table d)
    (n : ℕ) (T W : Topology) (D : Matrix) (ℓ : Side → ℝ)
    (p : ℕ → ℝ) (μ δ : ℝ) (hT : binary n T) (hW : binary n W)
    (hne : W ≠ T) (hw : widthAtMost d n T W) (hm : 0 < μ)
    (hl : ∀ s ∈ T, μ ≤ ℓ s) (herr : close n D (trueDistance T ℓ p) δ) :
    ∃ V, neighbor n W V ∧ μ / 6 - δ ≤ gain n W V D := by
  sorry

theorem refine_width {n : ℕ} {F G H : Topology} {d : ℕ} (h : binary n F) (g : binary n G) (v : binary n H)
    (hw : widthAtMost d n F G) (keep : G ∩ F ⊆ H) : widthAtMost d n F H := by
  sorry

theorem recovery_from_table (d : ℕ) (test : Table d)
    (n : ℕ) (T W V : Topology) (D : Matrix) (ℓ : Side → ℝ)
    (p : ℕ → ℝ) (μ δ : ℝ) (hT : binary n T) (hW : binary n W)
    (hw : widthAtMost d n T W) (hm : 0 < μ) (hl : ∀ s ∈ T, μ ≤ ℓ s)
    (herr : close n D (trueDistance T ℓ p) δ) (hδ : δ < μ / 6)
    (path : Relation.ReflTransGen (step n D) W V) (stop : terminal n D V) :
    V = T := by
  sorry

theorem no_infinite (n : ℕ) (D : Matrix) (run : ℕ → Topology) :
    ¬ ∀ i, step n D (run i) (run (i+1)) := by
  sorry

theorem reaches_terminal (n : ℕ) (D : Matrix) (W : Topology) :
    ∃ V, Relation.ReflTransGen (step n D) W V ∧ terminal n D V := by
  sorry

theorem reaches_truth (d : ℕ) (test : Table d)
    (n : ℕ) (T W : Topology) (D : Matrix) (ℓ : Side → ℝ)
    (p : ℕ → ℝ) (μ δ : ℝ) (hT : binary n T) (hW : binary n W)
    (hw : widthAtMost d n T W) (hm : 0 < μ) (hl : ∀ s ∈ T, μ ≤ ℓ s)
    (herr : close n D (trueDistance T ℓ p) δ) (hδ : δ < μ / 6) :
    Relation.ReflTransGen (step n D) W T ∧ terminal n D T := by
  sorry

theorem universal_equivalence :
    (∀ n T W, binary n T → binary n W → ∀ ℓ : Side → ℝ, (∀ s ∈ T, 0 < ℓ s) →
      ∀ p : ℕ → ℝ, terminal n (trueDistance T ℓ p) W → W = T) ↔
    (∀ n T W, binary n T → binary n W → W ≠ T → Disjoint W T →
      ∃ moves : List Topology, ∃ m : ℝ, 0 < m ∧ certificate n T W moves m) := by
  sorry

end BNNICertificatesChallenge
