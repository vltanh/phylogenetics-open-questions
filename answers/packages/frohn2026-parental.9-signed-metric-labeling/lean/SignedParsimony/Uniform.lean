module

public import SignedParsimony.Metric
public import SignedParsimony.Ledger

set_option autoImplicit false

@[expose] public section

namespace SignedParsimony

open Finset Relation
open scoped Classical

/-- `thm:uniform` -/
theorem uniform_extension (N : Network) (S : Finset ℕ) (label : Character)
    (labels : ∀ v ∈ N.leaves, label v ∈ S)
    (A : Lineage) (h : sourceLineage N S label A) :
    ∃ z : Coloring, (∀ v ∈ N.nodes, decode S z v = A v) ∧
      uniformCost N S label z = shift N S label + ppsCost N A := by
  obtain ⟨ok,eq⟩ := bit_extension labels h
  obtain ⟨z,hz,cost⟩ := metric_extension _ (fees N S) _ ok
  refine ⟨z,?_,cost.trans (congrArg _ eq)⟩
  intro v hv
  rw [decode,hz,read_encode h _ hv]

/-- `thm:uniform` -/
theorem uniform_projection (N : Network) (S : Finset ℕ) (label : Character)
    (labels : ∀ v ∈ N.leaves, label v ∈ S) (z : Coloring)
    (bound : uniformCost N S label z ≤ shift N S label + (fees N S).card) :
    sourceLineage N S label (decode S z) ∧
      shift N S label + ppsCost N (decode S z) ≤ uniformCost N S label z := by
  obtain ⟨ok,eq⟩ := metric_projection _ _ _ bound
  obtain ⟨h,le⟩ := bit_projection labels ok
  exact ⟨h,(Nat.add_le_add_left le _).trans eq.ge⟩

lemma score_bound {N : Network} {S : Finset ℕ} {label : Character} {A : Lineage}
    (labels : ∀ v ∈ N.leaves, label v ∈ S) (h : sourceLineage N S label A) :
    ppsCost N A ≤ (fees N S).card :=
  (bit_extension labels h).2.ge.trans (mass_bound _ _)

/-- `thm:uniform` Every coloring yields feasible lineages. An additive
error against any feasible reference is preserved under decoding. -/
theorem uniform_additive (N : Network) (b : N.Binary) (S : Finset ℕ)
    (a : ℕ) (ha : a ∈ S) (label : Character) (labels : ∀ v ∈ N.leaves, label v ∈ S)
    (z : Coloring) :
    sourceLineage N S label (safeDecode N S label a z) ∧
    shift N S label + ppsCost N (safeDecode N S label a z) ≤ uniformCost N S label z ∧
    ∀ k e : ℕ, uniformCost N S label z ≤ shift N S label + k + e →
      ppsCost N (safeDecode N S label a z) ≤ k + e := by
  have dec : sourceLineage N S label (safeDecode N S label a z) ∧
      shift N S label + ppsCost N (safeDecode N S label a z) ≤ uniformCost N S label z := by
    unfold safeDecode
    split_ifs with h
    · exact uniform_projection N S label labels z h
    have ok := constant_source N b S a ha label labels
    exact ⟨ok,(Nat.add_le_add_left (score_bound labels ok) _).trans (le_of_not_ge h)⟩
  refine ⟨dec.1,dec.2,?_⟩
  intro k e h
  rw [Nat.add_assoc] at h
  exact Nat.le_of_add_le_add_left (dec.2.trans h)

/-- `thm:uniform` -/
theorem uniform_budget (N : Network) (b : N.Binary) (S : Finset ℕ) (sub : S.Nonempty)
    (label : Character) (labels : ∀ v ∈ N.leaves, label v ∈ S) (k : ℕ) :
    (∃ A, sourceLineage N S label A ∧ ppsCost N A ≤ k) ↔
      ∃ z, uniformCost N S label z ≤ shift N S label + k := by
  constructor
  · rintro ⟨A,h,hk⟩
    obtain ⟨z,_,hc⟩ := uniform_extension N S label labels A h
    exact ⟨z,hc.le.trans (Nat.add_le_add_left hk _)⟩
  rintro ⟨z,hz⟩
  obtain ⟨a,ha⟩ := sub
  obtain ⟨ok,le,_⟩ := uniform_additive N b S a ha label labels z
  exact ⟨_,ok,Nat.le_of_add_le_add_left (le.trans hz)⟩

/-- `thm:uniform` -/
theorem uniform_optimum (N : Network) (b : N.Binary) (S : Finset ℕ) (sub : S.Nonempty)
    (label : Character) (labels : ∀ v ∈ N.leaves, label v ∈ S) :
    ∃ k, attainableMinimum (sourceLineage N S label) (ppsCost N) k ∧
      attainableMinimum (fun _ => True) (uniformCost N S label) (shift N S label + k) ∧
      ∀ z, uniformCost N S label z = shift N S label + k →
        sourceLineage N S label (decode S z) ∧ ppsCost N (decode S z) = k := by
  obtain ⟨A₀,h₀⟩ := source_witness N b S sub label labels
  have ex : ∃ k, ∃ A, sourceLineage N S label A ∧ ppsCost N A = k := ⟨_,A₀,h₀,rfl⟩
  let k := Nat.find ex
  obtain ⟨A,h,ha⟩ := Nat.find_spec ex
  have low (B) (hb : sourceLineage N S label B) : k ≤ ppsCost N B := Nat.find_min' ex ⟨B,hb,rfl⟩
  have upper : k ≤ (fees N S).card := (low _ h).trans (score_bound labels h)
  obtain ⟨z,_,hz⟩ := uniform_extension N S label labels A h
  rw [ha] at hz
  refine ⟨k,⟨⟨A,h,ha⟩,low⟩,⟨⟨z,trivial,hz⟩,?_⟩,?_⟩
  · intro y _
    by_cases bound : uniformCost N S label y ≤ shift N S label + (fees N S).card
    · obtain ⟨ok,le⟩ := uniform_projection N S label labels y bound
      exact (Nat.add_le_add_left (low _ ok) _).trans le
    exact (Nat.add_le_add_left upper _).trans (le_of_not_ge bound)
  intro y hy
  obtain ⟨ok,le⟩ := uniform_projection N S label labels y (hy.le.trans (Nat.add_le_add_left upper _))
  exact ⟨ok,le_antisymm (Nat.le_of_add_le_add_left (le.trans hy.le)) (low _ ok)⟩

end SignedParsimony
