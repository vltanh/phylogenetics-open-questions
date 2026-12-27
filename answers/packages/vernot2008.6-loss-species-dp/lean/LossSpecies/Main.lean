import LossSpecies.Decomposition
import LossSpecies.CapacityProof

set_option autoImplicit false

open scoped BigOperators

namespace LossSpecies

open Finset

/-- A fixed child partition is feasible exactly when each child is feasible, and the minima add. -/
theorem independent_child_minima {ι : Type} [Fintype ι]
    (rootCost : ℕ) (costs : ι → Set ℕ) (best : ι → Option ℕ)
    (minimum : ∀ i, IsMinimum (costs i) (best i)) :
    IsMinimum {n | ∃ child : ι → ℕ, (∀ i, child i ∈ costs i) ∧
      n = rootCost + ∑ i, child i}
      (if ∀ i, (best i).isSome then some (rootCost + ∑ i, (best i).getD 0) else none) := by
  classical
  by_cases feasible : ∀ i, (best i).isSome
  · rw [ite_eq_left feasible]
    have bound (i : ι) : (best i).getD 0 ∈ costs i ∧ ∀ c ∈ costs i, (best i).getD 0 ≤ c := by
      have h := minimum i
      cases hb : best i with
      | none =>
        have contradiction := feasible i
        simp [hb] at contradiction
      | some value => simpa [hb, IsMinimum] using h
    refine ⟨⟨fun i => (best i).getD 0, fun i => (bound i).1, rfl⟩, ?_⟩
    rintro m ⟨child, valid, rfl⟩
    exact Nat.add_le_add_left (Finset.sum_le_sum fun i _ => (bound i).2 _ (valid i)) rootCost
  · rw [ite_eq_right feasible]
    rintro _ ⟨child, valid, _⟩
    apply feasible
    intro i
    have h := minimum i
    cases hb : best i with
    | none => exact False.elim ((by simpa [hb, IsMinimum] using h : ∀ n, n ∉ costs i) _ (valid i))
    | some value => simp

/-- Minimizing over partition minima gives the minimum over all feasible partition realizations. -/
theorem partition_choice_minimum {P : Type} (costs : P → Set ℕ) (best : P → Option ℕ)
    (minimum : ∀ p, IsMinimum (costs p) (best p))
    (result : Option ℕ) (select : IsMinimum {n | ∃ p, best p = some n} result) :
    IsMinimum {n | ∃ p, n ∈ costs p} result := by
  have partition (p : P) (n : ℕ) (feasible : n ∈ costs p) :
      ∃ m, best p = some m ∧ m ≤ n := by
    have h := minimum p
    cases hb : best p with
    | none => exact False.elim ((by simpa [hb, IsMinimum] using h : ∀ k, k ∉ costs p) _ feasible)
    | some m => exact ⟨m, rfl, (by simpa [hb, IsMinimum] using h : m ∈ costs p ∧ ∀ k ∈ costs p, m ≤ k).2 _ feasible⟩
  cases result with
  | none =>
    rintro n ⟨p, feasible⟩
    obtain ⟨m, value, _⟩ := partition p n feasible
    exact select m ⟨p, value⟩
  | some n =>
    obtain ⟨⟨p,value⟩, lower⟩ := select
    refine ⟨⟨p, ?_⟩, ?_⟩
    · have h := minimum p
      rw [value] at h
      exact h.1
    · rintro m ⟨p', feasible⟩
      obtain ⟨k, value', bound⟩ := partition p' m feasible
      exact (lower k ⟨p', value'⟩).trans bound

/-- A feasible tuple minimizes the sum if and only if every component minimizes its term. -/
theorem minimizing_children_iff {ι : Type} [Fintype ι] (cost best : ι → ℕ)
    (lower : ∀ i, best i ≤ cost i) : (∑ i, cost i) = (∑ i, best i) ↔ ∀ i, cost i = best i := by
  constructor
  · intro equal i
    by_contra ne
    have less := Finset.sum_lt_sum (fun j _ => lower j)
      ⟨i, Finset.mem_univ _, lt_of_le_of_ne (lower i) (Ne.symm ne)⟩
    omega
  · intro same
    exact Finset.sum_congr rfl fun i _ => same i

/-- Distinct minimizing partitions give a disjoint sum of the products of child choices. -/
theorem partition_tie_product {P : Type} [Fintype P]
    (B : P → Type) [∀ p, Fintype (B p)] [∀ p, DecidableEq (B p)]
    (Choice : ∀ p, B p → Type) [∀ p b, Fintype (Choice p b)] :
    Fintype.card (Σ p, ∀ b, Choice p b) = ∑ p, ∏ b, Fintype.card (Choice p b) := by
  rw [Fintype.card_sigma]
  exact Finset.sum_congr rfl fun p _ => Fintype.card_pi

/-- A complete gene family's source origin incurs no penalty under the star comparison. -/
theorem complete_origin_penalty {X : Taxa} {G S : Tree} (hs : SpeciesOn S X)
    (complete : desc G G.root = X) : originPenalty G S = 0 := by
  classical
  unfold originPenalty
  apply ite_eq_right
  rintro ⟨_, c, hc, contains⟩
  have children := (hs.1.2.2.2.1 S.root ⟨c,hc⟩).1
  obtain ⟨d, hd, distinct⟩ := Finset.exists_mem_ne children c
  obtain ⟨x, hx⟩ := descendant_label hs.1 d
  have rootX : x ∈ X := hs.2.1 ▸ (desc_mono (strict_anc (strict_edge hd)) hx)
  have inc : x ∈ desc S c := contains (complete.symm ▸ rootX)
  exact Finset.disjoint_left.mp (disjoint_child_desc hs hd hc distinct) hx inc

/-- Summing a per-family star bound gives the complete-family comparison. -/
theorem complete_star_aggregate {X : Taxa} {genes : List Tree} {S T : Tree}
    (complete : ∀ G ∈ genes, desc G G.root = X) (hs : SpeciesOn S X)
    (bound : ∀ G ∈ genes, sourceLoss G T ≤ sourceLoss G S + originPenalty G S) :
    totalSource genes T ≤ totalSource genes S := by
  unfold totalSource
  have single : ∀ G ∈ genes, sourceLoss G T ≤ sourceLoss G S := by
    intro G hG
    simpa [complete_origin_penalty hs (complete G hG)] using bound G hG
  have combine (gs : List Tree) (h : ∀ G ∈ gs, sourceLoss G T ≤ sourceLoss G S) :
      (gs.map (fun G => sourceLoss G T)).sum ≤ (gs.map (fun G => sourceLoss G S)).sum := by
    induction gs with
    | nil => exact le_rfl
    | cons G gs ih =>
      exact Nat.add_le_add (h G List.mem_cons_self)
        (ih (fun K hK => h K (List.mem_cons_of_mem G hK)))
  exact combine genes single

end LossSpecies
