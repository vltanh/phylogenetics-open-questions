/- Draft Solution. Lean and the six pending proofs are deferred. -/
module

public import Mathlib

noncomputable section

@[expose] public section

namespace DecodingAttributionChallenge

abbrev Residue (m : ℕ) := Fin m × ℕ
abbrev Column (m : ℕ) := Finset (Residue m)
abbrev Alignment (m : ℕ) := List (Column m)
abbrev Counts (m : ℕ) := Fin m → ℕ
abbrev Homology (m : ℕ) := Residue m × Residue m

def rowTrace {m : ℕ} (i : Fin m) (A : Alignment m) : List ℕ :=
  A.flatMap fun C => ((C.filter fun p => p.1 = i).toList).map Prod.snd

def Valid {m : ℕ} (lengths : Counts m) (A : Alignment m) : Prop :=
  (∀ C ∈ A, C.Nonempty ∧ ∀ p ∈ C, ∀ q ∈ C, p.1 = q.1 → p = q) ∧
  ∀ i, rowTrace i A = List.range (lengths i)

def columnPairs {m : ℕ} (C : Column m) : Finset (Homology m) :=
  (C ×ˢ C).filter fun p => p.1.1 < p.2.1

def pairs {m : ℕ} : Alignment m → Finset (Homology m)
  | [] => ∅
  | C :: tail => columnPairs C ∪ pairs tail

def overlapAlignment {m : ℕ} (B R : Alignment m) : Alignment m :=
  R.flatMap fun C => (B.map fun D => C ∩ D).filter fun E => decide E.Nonempty

def misses {m : ℕ} (B R : Alignment m) : Finset (Homology m) :=
  pairs R \ pairs B

def attribution {m : ℕ} (B R S E : Alignment m) : ℕ × ℕ × ℕ :=
  let M := misses B R
  ((M \ pairs S).card, ((M ∩ pairs S) \ pairs E).card,
    (M ∩ pairs S ∩ pairs E).card)

def addColumn {m : ℕ} (c : Counts m) (C : Column m) : Counts m :=
  fun i => c i + (C.filter fun r => r.1 = i).card

abbrev Transition (m : ℕ) := Counts m × Counts m × Column m

def transitions {m : ℕ} : Counts m → Alignment m → List (Transition m)
  | _, [] => []
  | starts, C :: rest =>
      let ends := addColumn starts C
      (starts, ends, C) :: transitions ends rest

def Feasible {m : ℕ} (lengths : Counts m) (draws : List (Alignment m))
    (candidate : Alignment m) : Prop :=
  Valid lengths candidate ∧
  ∀ step ∈ transitions (fun _ => 0) candidate,
    ∃ A ∈ draws, step ∈ transitions (fun _ => 0) A

def weightedScore {m : ℕ} (draws : List (Alignment m)) (A : Alignment m) : ℕ :=
  (A.map fun C => C.card * (draws.filter fun D => decide (C ∈ D)).length).sum

def Maximizes {m : ℕ} (lengths : Counts m) (draws : List (Alignment m))
    (B : Alignment m) : Prop :=
  Feasible lengths draws B ∧
    ∀ A : Alignment m, Feasible lengths draws A → weightedScore draws A ≤ weightedScore draws B

def anchor : Column 4 := {(0, 0), (1, 0), (2, 0), (3, 0)}
def x₁ : Column 4 := {(0, 1)}
def x₂ : Column 4 := {(0, 2)}
def y₁ : Column 4 := {(1, 1)}
def y₂ : Column 4 := {(1, 2)}

def toyLengths : Counts 4 := fun i => if i < 2 then 3 else 1

def toyDraws : List (Alignment 4) :=
  [[anchor, x₁ ∪ y₁, x₂, y₂],
   [anchor, y₁, x₁ ∪ y₂, x₂],
   [anchor, x₁, x₂ ∪ y₁, y₂],
   [anchor, x₁, y₁, x₂ ∪ y₂]]

def toyDecode : Alignment 4 := [anchor, x₁, y₁, x₂, y₂]

def mean (values : List ℚ) : ℚ := values.sum / values.length

def «recall» {m : ℕ} (A R : Alignment m) : ℚ :=
  ((pairs A ∩ pairs R).card : ℚ) / (pairs R).card

def precision {m : ℕ} (A R : Alignment m) : ℚ :=
  ((pairs A ∩ pairs R).card : ℚ) / (pairs A).card

def expansion {m : ℕ} (A R : Alignment m) : ℚ :=
  (A.length : ℚ) / R.length

def pairFrequency {m : ℕ} (draws : List (Alignment m)) (e : Homology m) : ℚ :=
  mean (draws.map fun A => if e ∈ pairs A then 1 else 0)

/-- Theorem 1. The synthetic posterior is supported on valid, equal-length alignments. -/
theorem toyPosterior :
    ∀ A ∈ toyDraws, Valid toyLengths A ∧ A.length = 4 ∧ (pairs A).card = 7 := by
  sorry

/-- Theorem 1. Strict preference for the singleton tail under the historical objective. -/
theorem toyMaximizer :
    Maximizes toyLengths toyDraws toyDecode ∧
    ∀ B : Alignment 4, Maximizes toyLengths toyDraws B →
      B.length = 5 ∧ pairs B = pairs [anchor] ∧
      ∀ R ∈ toyDraws, expansion B R = 5/4 ∧ precision B R = 1 ∧ «recall» B R = 6/7 := by
  sorry

/-- Theorem 2. The pair intersection is itself realized by splitting reference columns. -/
theorem common_alignment {m : ℕ} (lengths : Counts m) (B R : Alignment m)
    (hB : Valid lengths B) (hR : Valid lengths R) :
    Valid lengths (overlapAlignment B R) ∧
      pairs (overlapAlignment B R) = pairs B ∩ pairs R := by
  sorry

/-- Theorem 2. Each attribution corner is compatible with the same point alignments. -/
theorem attributionCorners {m : ℕ} (lengths : Counts m) (B R : Alignment m)
    (hB : Valid lengths B) (hR : Valid lengths R)
    (hM : (misses B R).Nonempty) :
    let M := (misses B R).card
    ∀ triple ∈ ([(M, 0, 0), (0, M, 0), (0, 0, M)] : List (ℕ × ℕ × ℕ)),
      ∃ S E : Alignment m, Valid lengths S ∧ Valid lengths E ∧
        pairs B ∩ pairs R ⊆ pairs E ∧ pairs E ⊆ pairs S ∧ pairs S ⊆ pairs R ∧
        attribution B R S E = triple := by
  sorry

/-- Section 4. The draw-mean «recall» is the mean inclusion probability of reference pairs. -/
theorem recall_mean_frequency {m : ℕ} (draws : List (Alignment m)) (R : Alignment m)
    (hDraws : draws ≠ []) (hR : (pairs R).Nonempty) :
    mean (draws.map fun A => «recall» A R) =
      (∑ e ∈ pairs R, pairFrequency draws e) / (pairs R).card := by
  sorry

/-- Section 4. Signed decomposition of «recall» loss and expansion on fixed draws. -/
theorem same_draw_decomposition {m : ℕ} (draws : List (Alignment m)) (B R : Alignment m)
    (hDraws : draws ≠ []) (hR : (pairs R).Nonempty) (hColumns : R ≠ []) :
    (1 - «recall» B R =
      (1 - mean (draws.map fun A => «recall» A R)) +
        (mean (draws.map fun A => «recall» A R) - «recall» B R)) ∧
    (expansion B R - 1 =
      (mean (draws.map fun A => (A.length : ℚ)) / R.length - 1) +
        ((B.length : ℚ) - mean (draws.map fun A => (A.length : ℚ))) / R.length) := by
  sorry

end DecodingAttributionChallenge
