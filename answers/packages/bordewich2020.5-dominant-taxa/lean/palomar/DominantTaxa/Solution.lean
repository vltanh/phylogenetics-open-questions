module
public import DominantTaxa.Results
@[expose] public noncomputable section

namespace DominantTaxaChallenge
open DominantTaxa

theorem factor_iff {P : Table} {X : Finset ℕ} {k : ℕ} {r : Finset ℕ → ℕ}
    (hx : 2 ≤ X.card) (hd : Dense P X)
    (hr : ∀ C, Good P X C → Represents P X C (r C)) :
    feasible k P X ↔ ∀ U, Good P X U → 2 ≤ U.card → feasible k P (Reps P X U r) := by
  exact DominantTaxa.factor_iff hx hd hr

theorem small_obstruction {P : Table} {X : Finset ℕ} {k w : ℕ} {r : Finset ℕ → ℕ}
    (hx : 2 ≤ X.card) (hd : Dense P X)
    (hr : ∀ C, Good P X C → Represents P X C (r C))
    (hw : ∀ U, Good P X U → (Reps P X U r).card ≤ w)
    (hno : ¬ feasible k P X) :
    ∃ Y ⊆ X, Y.card ≤ w ∧ ¬ feasible k P Y := by
  exact DominantTaxa.small_obstruction hx hd hr hw hno

theorem unbounded_at_one (n : ℕ) (hn : 3 ≤ n) :
    ∃ (P : Table) (X : Finset ℕ), X.card = n ∧ Dense P X ∧
      feasible 1 P X ∧ ¬ feasible 0 P X ∧
      ∀ C, SN P X C → C = X ∨ C.card = 1 := by
  exact DominantTaxa.unbounded_at_one n hn

theorem three_taxa {P : Table} {X : Finset ℕ} {k : ℕ}
    (hx : X.card = 3) (hd : Dense P X) :
    feasible k P X ↔
      (outgroups P X).card ≤ k + 1 := by
  exact DominantTaxa.three_taxa hx hd

theorem factor_step {k x : ℕ} {P : Table} {X C : Nodes}
    (h : Dense P X) (g : SN P X C) (p : Represents P X C x) :
    feasible k P X ↔ feasible k P C ∧ feasible k P (quotientSet X C x) :=
  DominantTaxa.factor_step h g p

theorem recursive_obstruction {P : Table} {X : Nodes} {k w : ℕ}
    (h : Dense P X) (p : Width P w X) (n : ¬feasible k P X) :
    ∃ Y ⊆ X, Y.card ≤ w ∧ ¬feasible k P Y :=
  DominantTaxa.recursive_obstruction h p n

theorem greedy_width {P : Table} {X C : Nodes} {w x : ℕ}
    (h : Dense P X) (g : SN P X C) (p : Represents P X C x) :
    Width P w X ↔ Width P w C ∧ Width P w (quotientSet X C x) :=
  DominantTaxa.greedy_width h g p

theorem static_width {P : Table} {X : Nodes} {w : ℕ} {r : Nodes → ℕ}
    (hx : 2 ≤ X.card) (hd : Dense P X)
    (hr : ∀ C, Good P X C → Represents P X C (r C))
    (hw : ∀ U, Good P X U → (Reps P X U r).card ≤ w) :
    Width P w X :=
  DominantTaxa.static_width hx hd hr hw

theorem irreducible_width {P : Table} {X : Nodes} {w : ℕ}
    (t : ∀ C, SN P X C → C = X ∨ C.card = 1) (g : Width P w X) : X.card ≤ w :=
  DominantTaxa.irreducible_width t g

theorem outgroup_bound {P : Table} {X : Finset ℕ} {k : ℕ}
    (hx : X.card = 3) (hd : Dense P X) (h : feasible k P X) :
    (outgroups P X).card ≤ k+1 :=
  DominantTaxa.outgroup_bound hx hd h

end DominantTaxaChallenge
