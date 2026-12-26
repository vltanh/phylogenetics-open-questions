module
public import CompartmentProfiles.Defs

@[expose] public noncomputable section

namespace CompartmentProfiles

abbrev Association (k : ℕ) := Fin k → Fin 3
abbrev ExternalWord (k : ℕ) := BlockSite k → Bool

def indicatorWord {k : ℕ} (a : Association k) : ExternalWord k := fun j => decide (j.2 = a j.1)

def dissimilarity {k : ℕ} (a b : Association k) : ℕ :=
  (Finset.univ.filter fun i => a i ≠ b i).card

def joinedWord {k : ℕ} (a b : Association k) : ExternalWord k :=
  fun j => indicatorWord a j || indicatorWord b j

def commonWord {k : ℕ} (a b : Association k) : ExternalWord k :=
  fun j => indicatorWord a j && indicatorWord b j

def externalProfile {k : ℕ} (a : Association k) (x : ExternalWord k) : ℕ :=
  match assembledTree a with
  | none => 0
  | some T => ∑ j : BlockSite k, unitMessage (privateColumn j) T (x j)

def blockEnvelope {k : ℕ} (x : ExternalWord k) : ℕ :=
  finiteMinimum fun a => externalProfile a x

def wordPenalty {k : ℕ} (a : Association k) (x : ExternalWord k) (i : Fin k) : ℕ :=
  ∑ j : Fin 3, if x (i,j) = true ∧ j ≠ a i then 1 else 0

def addClause {k : ℕ} (c : ℝ) (u : BlockSite k → Bool → ℝ) (x : ExternalWord k) : ℝ :=
  c + addSites u x

def hitCost (t : Fin 3) (v : Fin 3 → Bool) : ℕ :=
  ∑ j : Fin 3, if v j = true ∧ j ≠ t then 1 else 0

def excess (v : Fin 3 → Bool) : ℕ := (Finset.univ.filter fun j => v j = true).card - 1

def additiveEnvelope {k : ℕ} {L : Type} [Fintype L] [Nonempty L] (c : L → ℝ)
    (u : L → BlockSite k → Bool → ℝ) (x : ExternalWord k) : ℝ :=
  finiteMinimum fun l => addClause (c l) (u l) x

def slopeTable (k : ℕ) : BlockSite k → Bool → ℝ := fun _ b => if b then 2/3 else 0

def representedCosts {k : ℕ} (a : Association k) : BlockSite k → Bool → ℝ :=
  fun j b => if b = true ∧ j.2 ≠ a j.1 then 1 else 0

def anchorCost {k : ℕ} (x y : ExternalWord k) : ℝ :=
  ∑ j, 2 * (unitChange (x j) (y j) : ℝ)

def anchored {k : ℕ} (f : ExternalWord k → ℝ) (x : ExternalWord k) : ℝ :=
  finiteMinimum fun y => f y + anchorCost x y

def effectiveTable {k : ℕ} (u : BlockSite k → Bool → ℝ) (j : BlockSite k) (p : Bool) : ℝ :=
  finiteMinimum (fun q => u j q + 2*(unitChange p q : ℝ))

end CompartmentProfiles
