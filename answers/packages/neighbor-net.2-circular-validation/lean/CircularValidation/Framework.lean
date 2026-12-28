module

public import CircularValidation.Fit
public import CircularValidation.Contrast

set_option autoImplicit false

@[expose] public section

namespace CircularValidation
noncomputable section
open Finset
open scoped Classical

variable {n : ℕ} {d o f : Distance n} {p q u v : Chord n} {x y a b c e : Fin n}
  {ε η : ℝ} {t : Quartet n} {w z : Chord n → ℝ}


def treeCondition (d : Distance n) :=
  fourPoint d ∧ ∀ i j k, d i j ≤ d i k + d k j

def rejectsTree (ε : ℝ) (o : Distance n) :=
  (∃ t, t.distinct ∧ 4*ε < gap o t) ∨
  (∃ i j k, o i k + o k j + 3*ε < o i j)

def rejectsCircular (ε : ℝ) (o : Distance n) :=
  ∀ σ, rejectsOrder ε (inOrder σ o)

def covered (ε : ℝ) (d o : Distance n) :=
  (∀ σ t, ¬reportsError ε (inOrder σ d) (inOrder σ o) t) ∧
  (∀ B, properSide B → |isolation o B - isolation d B| ≤ 2*ε) ∧
  (∀ σ f g z, fitting (inOrder σ d) f → circular g → dualFeasible z → ∀ p ∈ chords n,
    |coefficient g p - coefficient f p| ≤ fitRadius ε (inOrder σ o) g z) ∧
  (∀ σ g z, circular (inOrder σ d) → dualFeasible z →
    squareLoss g (inOrder σ o) - dualGap (inOrder σ o) g z ≤ (chords n).card * ε^2) ∧
  (∀ B C t, paired B t → side C t.a t.e t.c t.b →
    2*ε < isolation o B → 2*ε < isolation o C →
    t.distinct ∧ 4*ε < gap o t ∧ 0 < gap d t) ∧
  (treeCondition d → ¬rejectsTree ε o) ∧
  ((∃ σ, circular (inOrder σ d)) → ¬rejectsCircular ε o)

def fitThreshold (n : ℕ) (ε : ℝ) := (1 + Real.sqrt (chords n).card / 2) * ε

def recovered (ε : ℝ) (d o : Distance n) :=
  (∀ σ, ¬rejectsOrder ε (inOrder σ o) ↔ circular (inOrder σ d)) ∧
  (¬rejectsTree ε o ↔ treeCondition d) ∧
  (∀ B, properSide B → (2*ε < isolation o B ↔ 0 < isolation d B)) ∧
  (∀ σ f g, fitting (inOrder σ d) f → fitting (inOrder σ o) g → ∀ p ∈ chords n,
    fitThreshold n ε < coefficient g p ↔ 0 < coefficient f p) ∧
  (∀ σ f g z, fitting (inOrder σ d) f → circular g → dualFeasible z →
    dualGap (inOrder σ o) g z ≤ ε^2 → ∀ p ∈ chords n,
    fitRadius ε (inOrder σ o) g z < coefficient g p ↔ 0 < coefficient f p) ∧
  (¬fourPoint d → ∀ σ, circular (inOrder σ d) → ∀ p q,
    strongestPair (coefficient (inOrder σ o)) p q →
      4 * ε < gap (inOrder σ o) (witness p q))

end
end CircularValidation
