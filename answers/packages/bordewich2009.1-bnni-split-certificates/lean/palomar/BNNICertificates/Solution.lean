module
public import BNNICertificates.Results
public section

namespace BNNICertificatesChallenge
open BNNICertificates

theorem pairAlternative (n : ℕ) (T W : Topology) (hT : binary n T) (hW : binary n W) :
    (∀ ℓ : Side → ℝ, (∀ s ∈ T, 0 < ℓ s) →
      ∃ V, step n (trueDistance T ℓ (fun _ => 0)) W V) ↔
    ∃ moves : List Topology, ∃ m : ℝ, 0 < m ∧ certificate n T W moves m :=
  BNNICertificates.pairAlternative n T W hT hW

theorem smallCertificate (n : ℕ) (T W : Topology) (hn : n ≤ 10)
    (hT : binary n T) (hW : binary n W) (hne : W ≠ T) (hd : Disjoint W T) :
    ∃ moves : List Topology, moves.length ≤ 6 ∧ certificate n T W moves (1 / 6) :=
  BNNICertificates.smallCertificate n T W hn hT hW hne hd

theorem preserveSplit (n : ℕ) (T W V : Topology) (D : Matrix) (ℓ : Side → ℝ)
    (p : ℕ → ℝ) (μ δ : ℝ) (hT : binary n T) (hm : 0 < μ)
    (hl : ∀ s ∈ T, μ ≤ ℓ s) (herr : close n D (trueDistance T ℓ p) δ)
    (hδ : δ < μ / 2) (hs : step n D W V) : W ∩ T ⊆ V :=
  BNNICertificates.preserveSplit n T W V D ℓ p μ δ hT hm hl herr hδ hs

theorem boundedDescent (n : ℕ) (T W : Topology) (D : Matrix) (ℓ : Side → ℝ)
    (p : ℕ → ℝ) (μ δ : ℝ) (hT : binary n T) (hW : binary n W)
    (hne : W ≠ T) (hw : widthAtMost 10 n T W) (hm : 0 < μ)
    (hl : ∀ s ∈ T, μ ≤ ℓ s) (herr : close n D (trueDistance T ℓ p) δ)
    (hδ : δ < μ / 6) : ∃ V, neighbor n W V ∧ μ / 6 - δ ≤ gain n W V D :=
  BNNICertificates.boundedDescent n T W D ℓ p μ δ hT hW hne hw hm hl herr hδ

theorem boundedRecovery (n : ℕ) (T W V : Topology) (D : Matrix) (ℓ : Side → ℝ)
    (p : ℕ → ℝ) (μ δ : ℝ) (hT : binary n T) (hW : binary n W)
    (hw : widthAtMost 10 n T W) (hm : 0 < μ) (hl : ∀ s ∈ T, μ ≤ ℓ s)
    (herr : close n D (trueDistance T ℓ p) δ) (hδ : δ < μ / 6)
    (path : Relation.ReflTransGen (step n D) W V) (stop : terminal n D V) :
    V = T :=
  BNNICertificates.boundedRecovery n T W V D ℓ p μ δ hT hW hw hm hl herr hδ path stop

end BNNICertificatesChallenge
