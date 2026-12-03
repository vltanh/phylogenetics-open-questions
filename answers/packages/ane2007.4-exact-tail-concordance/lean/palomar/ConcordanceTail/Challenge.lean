import ConcordanceTail.Defs

open scoped BigOperators
open ConcordanceTail Filter Set

namespace ConcordanceTailChallenge

variable {T : Type} [Fintype T] [DecidableEq T]

theorem dirichlet_conditional {g : ℕ} (α : ℝ) (b : T → ℝ) (L : Fin g → T → ℝ)
    (ha : 0 < α) (hb : ∀ t, 0 < b t) (hn : total b = 1)
    (hL : ∀ i t, 0 ≤ L i t) (hz : ∀ i, 0 < ∑ t, b t * L i t)
    (x : Fin g → T) (hx : 0 < jointWeight α b L x) (i : Fin g) (t : T) :
    norm (fun u => jointWeight α b L (Function.update x i u)) t = conditional α b L x i t := by
  sorry

theorem exact_tail_and_cost (α U : ℝ) (b L : T → ℝ) (n : T → ℕ) (B : Finset T)
    (ha : 0 < α) (hb : ∀ t, 0 < b t) (hn : total b = 1)
    (hL : ∀ t, 0 ≤ L t) (hu : 0 ≤ U)
    (tail : ∀ t ∉ B, n t = 0 ∧ L t ≤ U)
    (hW : 0 < total (likelihoodWeight α b L n)) :
    (∀ t, repeatMass (trialMass α U b L n B) t = norm (likelihoodWeight α b L n) t) ∧
    repeatTailCalls (trialMass α U b L n B) (tailTrial α U b L n B) =
      envelopeMass α U b B / total (likelihoodWeight α b L n) := by
  sorry

theorem complement_rank (N : ℕ) (B : Finset ℕ) (hB : ∀ j ∈ B, j < N)
    (r : ℕ) (hr : r < N - B.card) :
    complementRank B r < N ∧ complementRank B r ∉ B ∧
      ((Finset.range (complementRank B r)) \ B).card = r := by
  sorry

theorem random_scan_bound {g : ℕ} (hg : 2 ≤ g) (α c : ℝ) (b : T → ℝ)
    (L : Fin g → T → ℝ) (m M : Fin g → ℝ)
    (ha : 0 < α) (hb : ∀ t, 0 < b t) (hn : total b = 1)
    (bounds : ∀ i t, 0 ≤ m i ∧ m i ≤ L i t ∧ L i t ≤ M i)
    (hz : ∀ i, 0 < ∑ t, b t * L i t)
    (hc : ∀ i, M i / (α * (∑ t, b t * L i t) + ((g : ℝ)-2)*m i + M i) ≤ c)
    (contract : ((g : ℝ)-1)*c < 1) (x : Fin g → T) (k : ℕ) :
    tv ((step (randomScan α b L))^[k] (pointLaw x)) (norm (jointWeight α b L)) ≤
      g * (1 - (1 - ((g : ℝ)-1)*c)/g)^k := by
  sorry

theorem hard_cutoff_tv {X : Type} [Fintype X] (p : X → ℝ) (S : X → Prop)
    (hp : ∀ x, 0 ≤ p x) (mass : total p = 1) (hS : 0 < total (onSupport S p)) :
    tv p (norm (onSupport S p)) = 1 - total (onSupport S p) := by
  sorry

theorem omitted_joint_bound {g : ℕ} (hg : 2 ≤ g) (α : ℝ) (b : T → ℝ)
    (L : Fin g → T → ℝ) (S : Fin g → Finset T) (Mout : Fin g → ℝ)
    (ha : 0 < α) (hb : ∀ t, 0 < b t) (hn : total b = 1)
    (hL : ∀ i t, 0 ≤ L i t) (hz : ∀ i, 0 < ∑ t, b t * L i t)
    (hout : ∀ i, 0 ≤ Mout i ∧ ∀ t ∉ S i, L i t ≤ Mout i) :
    1 - total (onSupport (fun z => ∀ i, z i ∈ S i) (norm (jointWeight α b L))) ≤
      min 1 (∑ i : Fin g,
        (α * sumOn (Finset.univ \ S i) (fun t => b t * L i t) + ((g : ℝ)-1)*Mout i) /
        (α * (∑ t, b t * L i t) + ((g : ℝ)-1)*Mout i)) := by
  sorry

theorem hard_cutoff_separation :
    Tendsto singleOmission (nhdsWithin 0 (Ioi 0)) (nhds 0) ∧
      Tendsto (fun ε : ℝ =>
        norm (jointWeight (ε^3) (fun _ : Fin 3 => (1:ℝ)/3) (truncatedRay ε)) (fun _ => 2))
        (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
  sorry

end ConcordanceTailChallenge
