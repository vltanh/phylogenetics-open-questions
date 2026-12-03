module

public import PhylogeneticNumber.Model

@[expose] public section

namespace PhylogeneticNumberChallenge

open PhylogeneticNumber

/-- Lemma 1. Hamming saturation forces connected code fibers and
only the observed codes in the projection. -/
theorem saturatedProjection {n k : ℕ} (T : Tree n) (code : Vertex n → Code k)
    (P : Finset (Code k)) (ℓ : ℕ) (positive : 1 ≤ ℓ)
    (size : P.card = k*(2*ℓ-1)+1)
    (present : ∀ p ∈ P, ∃ v, code v = p)
    (cap : binaryCap T code ℓ) : saturated T code P := by
  exact PhylogeneticNumber.saturatedProjection T code P ℓ positive size present cap

/-- Lemma 2. A bounded-component saturated binary code tree exists
with ℓ distant marked fibers. The width is that of the two prefix blocks. -/
theorem constructScaffold (ℓ : ℕ) (large : 2 ≤ ℓ) :
    ∃ (P M : Finset (Code (width ℓ))),
      P.card = width ℓ*(2*ℓ-1)+1 ∧ M ⊆ P ∧ M.card = ℓ ∧
      far M ℓ ∧ Phylogeny P ℓ := by
  exact PhylogeneticNumber.constructScaffold ℓ large

/-- Lemma 3. In a ternary coordinate the state-two witnesses exclude
a monochromatic path joining two distant marked fibers. -/
theorem separateMarkers {n k : ℕ} (T : Tree n) (code : Vertex n → Code k)
    (P M : Finset (Code k)) (ℓ : ℕ) (color : Vertex n → Fin 3)
    (reduced : saturated T code P) (marks : M ⊆ P)
    (bounded : M.card ≤ ℓ) (distance : far M ℓ)
    (cap : ∀ s, componentCount T color s ≤ ℓ)
    (witness : ∀ p ∈ P \ M, ∃ v, code v = p ∧ color v = 2)
    (x y : Vertex n) (mx : code x ∈ M) (my : code y ∈ M)
    (different : code x ≠ code y) (s : Fin 3) (bit : s ≠ 2) :
    ¬ connectedWithin T color s x y := by
  exact PhylogeneticNumber.separateMarkers T code P M ℓ color reduced marks bounded distance cap witness x y mx my different s bit

/-- Theorem 4. Correctness of the reduction, given the binary scaffold.
The quantifiers permit ancestral labels outside the output input set. -/
theorem reductionCorrect {m k : ℕ} {r : Fin m → ℕ} (S : Finset (Row r))
    (used : ∀ j (s : Fin (r j)), ∃ x ∈ S, x j = s)
    (nontrivial : Nonempty (Tests S)) (ℓ : ℕ) (budget : ℓ = S.card+2)
    (P M : Finset (Code k)) (main : Code k) (chosen : main ∈ M)
    (count : P.card = k*(2*ℓ-1)+1) (sub : M ⊆ P) (markCount : M.card = ℓ)
    (distance : far M ℓ) (fits : Phylogeny P ℓ) :
    Phylogeny (outputRows S P M main) ℓ ↔ Phylogeny S 1 := by
  exact PhylogeneticNumber.reductionCorrect S used nontrivial ℓ budget P M main chosen count sub markCount distance fits

end PhylogeneticNumberChallenge
