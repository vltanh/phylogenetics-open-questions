module

public import Mathlib

/-! Finite stationary symmetric model on concrete unrooted binary topologies.
A catalogue contains one representative of each internal vertex relabelling. -/

@[expose] public section

namespace ParsimonyTies

abbrev Vertex (n : ℕ) := Fin n ⊕ Fin (n - 2)
abbrev Graph (n : ℕ) := Vertex n → Vertex n → Bool
abbrev Column (n r : ℕ) := Fin n → Fin r
abbrev DataSet (n r k : ℕ) := Fin k → Column n r
abbrev Parameters (n : ℕ) := Vertex n → Vertex n → ℝ
abbrev Rule (n r k : ℕ) := DataSet n r k → Graph n → ℝ

def number {n : ℕ} : Vertex n → ℕ :=
  Sum.elim Fin.val (fun i => n + i.val)

noncomputable def degree {n : ℕ} (T : Graph n) (u : Vertex n) : ℕ := by
  classical
  exact (Finset.univ.filter fun v => T u v = true).card

/-- Connectivity via cuts. With the prescribed degrees the edge count is V−1. -/
def binary {n : ℕ} (T : Graph n) : Prop :=
  (∀ u, T u u = false) ∧ (∀ u v, T u v = T v u) ∧
  (∀ i : Fin n, degree T (.inl i) = 1) ∧
  (∀ j : Fin (n - 2), degree T (.inr j) = 3) ∧
  ∀ S : Set (Vertex n), S.Nonempty → Sᶜ.Nonempty →
    ∃ u ∈ S, ∃ v ∉ S, T u v = true

def isomorphic {n : ℕ} (T U : Graph n) : Prop :=
  ∃ f : Equiv.Perm (Vertex n),
    (∀ i : Fin n, f (.inl i) = .inl i) ∧ ∀ u v, T u v = U (f u) (f v)

def representsTrees {n : ℕ} (C : Finset (Graph n)) : Prop :=
  (∀ T ∈ C, binary T) ∧
  (∀ T, binary T → ∃ U ∈ C, isomorphic T U) ∧
  (∀ T ∈ C, ∀ U ∈ C, isomorphic T U → T = U)

noncomputable def edges {n : ℕ} (T : Graph n) : Finset (Vertex n × Vertex n) := by
  classical
  exact Finset.univ.filter fun e => T e.1 e.2 = true ∧ number e.1 < number e.2

def legal {n : ℕ} (r : ℕ) (T : Graph n) (p : Parameters n) : Prop :=
  ∀ e ∈ edges T, 0 < p e.1 e.2 ∧ p e.1 e.2 < 1 / (r : ℝ)

noncomputable def siteScore {n r : ℕ} (T : Graph n) (x : Column n r) : ℕ := by
  classical
  exact sInf {z | ∃ g : Vertex n → Fin r, (∀ i, g (.inl i) = x i) ∧
    (Finset.filter (fun e => g e.1 ≠ g e.2) (edges T)).card = z}

noncomputable def score {n r k : ℕ} (T : Graph n) (x : DataSet n r k) : ℕ :=
  ∑ i, siteScore T (x i)

noncomputable def siteLaw {n r : ℕ} (T : Graph n) (p : Parameters n)
    (x : Column n r) : ℝ := by
  classical
  exact ∑ g : Vertex n → Fin r, if ∀ i, g (.inl i) = x i then
    (1 / (r : ℝ)) * ∏ e ∈ edges T, (if g e.1 = g e.2 then
      1 - ((r : ℝ) - 1) * p e.1 e.2 else p e.1 e.2) else 0

noncomputable def correct {n r k : ℕ} (D : Rule n r k)
    (T : Graph n) (p : Parameters n) : ℝ :=
  ∑ x : DataSet n r k, (∏ i, siteLaw T p (x i)) * D x T

def stochastic {n r k : ℕ} (C : Finset (Graph n)) (D : Rule n r k) : Prop :=
  (∀ x, ∀ T, 0 ≤ D x T) ∧ (∀ x T, T ∉ C → D x T = 0) ∧ ∀ x, ∑ T ∈ C, D x T = 1

def admissible {n r k : ℕ} (C : Finset (Graph n)) (D : Rule n r k) : Prop :=
  ∀ F : Rule n r k, stochastic C F →
    (∀ T ∈ C, ∀ p, legal r T p → correct D T p ≤ correct F T p) →
    ∀ T ∈ C, ∀ p, legal r T p → correct F T p = correct D T p

def minimumScore {n r k : ℕ} (C : Finset (Graph n)) (x : DataSet n r k) (T : Graph n) : Prop :=
  T ∈ C ∧ ∀ U ∈ C, score T x ≤ score U x

/-- An injection on C encodes any fixed total priority order. -/
def priorityChoice {n r k : ℕ} (C : Finset (Graph n)) (rank : Graph n → ℕ)
    (x : DataSet n r k) (T : Graph n) : Prop :=
  minimumScore C x T ∧ ∀ U, minimumScore C x U → rank T ≤ rank U

/-- Every neighborhood inside the legal box contains a strict improvement. Openness of
the strict-gain set follows separately by continuity of the finite polynomial risks. -/
def denseGain {n r k : ℕ} (T : Graph n) (D F : Rule n r k) : Prop :=
  ∀ p, legal r T p → ∀ ε : ℝ, 0 < ε → ∃ q, legal r T q ∧
    (∀ e ∈ edges T, |p e.1 e.2 - q e.1 e.2| < ε) ∧ correct D T q < correct F T q

end ParsimonyTies

namespace ParsimonyTiesChallenge

open ParsimonyTies

/-- Theorem 1. Fixed-priority MP is admissible against every randomized rule. -/
theorem priority_admissible {n r k : ℕ} (hn : 3 ≤ n) (hr : 2 ≤ r) (hk : 1 ≤ k)
    (C : Finset (Graph n)) (hC : representsTrees C) (rank : Graph n → ℕ)
    (hRank : Set.InjOn rank (↑C : Set (Graph n))) (D : Rule n r k)
    (hD : stochastic C D) (hChoice : ∀ x T, D x T = 1 ↔ priorityChoice C rank x T) :
    admissible C D := by
  sorry

/-- Theorem 4. A single decision rule improves a full-support MP tie rule on a dense
set of legal parameters for every topology, with weak gain everywhere. -/
theorem stochastic_ties_dominated {n r k : ℕ} (hn : 5 ≤ n) (hr : 2 ≤ r) (hk : 16 ≤ k)
    (C : Finset (Graph n)) (hC : representsTrees C) (D : Rule n r k)
    (hD : stochastic C D) (hSupport : ∀ x T, 0 < D x T ↔ minimumScore C x T) :
    ∃ F : Rule n r k, stochastic C F ∧
      (∀ T ∈ C, ∀ p, legal r T p → correct D T p ≤ correct F T p) ∧
      (∀ T ∈ C, denseGain T D F) ∧
      (∀ x T, 0 < F x T ↔ minimumScore C x T) := by
  sorry

end ParsimonyTiesChallenge
