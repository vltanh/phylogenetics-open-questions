module

public import CoupledQuartets.Model

@[expose] public section

noncomputable section

namespace CoupledQuartets


variable {q : ℕ} {G : Type} [Fintype G]

/-- All row observations at a locus arise from one outcome. -/
def jointLaw (readout : G → Fin q → Resolution) (p : CFTable q) : Prop :=
  ∃ w : G → ℝ, (∀ g, 0 ≤ w g) ∧ ∑ g, w g = 1 ∧
    ∀ k i, p k i = ∑ g with readout g k = i, w g

def tableOf (readout : G → Fin q → Resolution) (d : G → ℕ) : Counts q :=
  fun k i => ∑ g with readout g k = i, d g

def maximizers {T : Type} (I : T → Set (CFTable q)) (c : Counts q) : Set T :=
  {t | ∀ u, profile (I u) c ≤ profile (I t) c}

def signature {T : Type} (I : T → Set (CFTable q)) (p : CFTable q) : Set T :=
  {t | p ∈ I t}

def optimal {T : Type} (I : T → Set (CFTable q)) (c : Counts q) : Set (CFTable q) :=
  {p | (∃ t, p ∈ I t) ∧ ∀ t b, b ∈ I t → score c b ≤ score c p}

end CoupledQuartets
