module
public import Mathlib
public section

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

end BNNICertificates

namespace BNNICertificatesChallenge
open BNNICertificates

theorem pairAlternative (n : ℕ) (T W : Topology) (hT : binary n T) (hW : binary n W) :
    (∀ ℓ : Side → ℝ, (∀ s ∈ T, 0 < ℓ s) →
      ∃ V, step n (trueDistance T ℓ (fun _ => 0)) W V) ↔
    ∃ moves : List Topology, ∃ m : ℝ, 0 < m ∧ certificate n T W moves m := by
  sorry

theorem smallCertificate (n : ℕ) (T W : Topology) (hn : n ≤ 10)
    (hT : binary n T) (hW : binary n W) (hne : W ≠ T) (hd : Disjoint W T) :
    ∃ moves : List Topology, moves.length ≤ 6 ∧ certificate n T W moves (1 / 6) := by
  sorry

theorem preserveSplit (n : ℕ) (T W V : Topology) (D : Matrix) (ℓ : Side → ℝ)
    (p : ℕ → ℝ) (μ δ : ℝ) (hT : binary n T) (hm : 0 < μ)
    (hl : ∀ s ∈ T, μ ≤ ℓ s) (herr : close n D (trueDistance T ℓ p) δ)
    (hδ : δ < μ / 2) (hs : step n D W V) : W ∩ T ⊆ V := by
  sorry

theorem boundedDescent (n : ℕ) (T W : Topology) (D : Matrix) (ℓ : Side → ℝ)
    (p : ℕ → ℝ) (μ δ : ℝ) (hT : binary n T) (hW : binary n W)
    (hne : W ≠ T) (hw : widthAtMost 10 n T W) (hm : 0 < μ)
    (hl : ∀ s ∈ T, μ ≤ ℓ s) (herr : close n D (trueDistance T ℓ p) δ)
    (hδ : δ < μ / 6) : ∃ V, neighbor n W V ∧ μ / 6 - δ ≤ gain n W V D := by
  sorry

theorem boundedRecovery (n : ℕ) (T W V : Topology) (D : Matrix) (ℓ : Side → ℝ)
    (p : ℕ → ℝ) (μ δ : ℝ) (hT : binary n T) (hW : binary n W)
    (hw : widthAtMost 10 n T W) (hm : 0 < μ) (hl : ∀ s ∈ T, μ ≤ ℓ s)
    (herr : close n D (trueDistance T ℓ p) δ) (hδ : δ < μ / 6)
    (path : Relation.ReflTransGen (step n D) W V) (stop : terminal n D V) :
    V = T := by
  sorry

end BNNICertificatesChallenge
