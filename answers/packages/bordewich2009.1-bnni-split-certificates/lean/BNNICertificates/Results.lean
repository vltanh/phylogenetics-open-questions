module
public import BNNICertificates.Finish
public section

namespace BNNICertificates.EnumerationGoals

def smallCertificate : Prop := ∀ (n : ℕ) (T W : Topology) (_ : n ≤ 10)
    (_ : binary n T) (_ : binary n W) (_ : W ≠ T) (_ : Disjoint W T),
    ∃ moves : List Topology, moves.length ≤ 6 ∧ certificate n T W moves (1 / 6)

def boundedDescent : Prop := ∀ (n : ℕ) (T W : Topology) (D : Matrix) (ℓ : Side → ℝ)
    (p : ℕ → ℝ) (μ δ : ℝ) (_ : binary n T) (_ : binary n W)
    (_ : W ≠ T) (_ : widthAtMost 10 n T W) (_ : 0 < μ)
    (_ : ∀ s ∈ T, μ ≤ ℓ s) (_ : close n D (trueDistance T ℓ p) δ)
    (_ : δ < μ / 6),
    ∃ V, neighbor n W V ∧ μ / 6 - δ ≤ gain n W V D

def boundedRecovery : Prop := ∀ (n : ℕ) (T W V : Topology) (D : Matrix) (ℓ : Side → ℝ)
    (p : ℕ → ℝ) (μ δ : ℝ) (_ : binary n T) (_ : binary n W)
    (_ : widthAtMost 10 n T W) (_ : 0 < μ) (_ : ∀ s ∈ T, μ ≤ ℓ s)
    (_ : close n D (trueDistance T ℓ p) δ) (_ : δ < μ / 6)
    (_ : Relation.ReflTransGen (step n D) W V) (_ : terminal n D V),
    V = T

end BNNICertificates.EnumerationGoals
