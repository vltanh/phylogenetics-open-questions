module
public import StemShift.Obstruction
import Mathlib.Tactic
@[expose] public noncomputable section
namespace StemShift
open Finset
open scoped Classical

variable {S T K V : Type}

theorem sameDepths (p q : List (ℝ × V))
    (noOpen : ∀ (r : List (ℝ × V)) (d : ℝ) (i j : V) s t,
      p = r ++ (d,i)::s → q = r ++ (d,j)::t → i = j)
    (eq : p.map Prod.fst = q.map Prod.fst) : p = q := by
  induction p generalizing q with
  | nil => simpa using eq.symm
  | cons head p ih =>
    rcases head with ⟨d,i⟩
    rcases q with _|⟨⟨e,j⟩,q⟩
    · simp at eq
    simp only [List.map_cons, List.cons.injEq] at eq
    obtain ⟨rfl,h⟩ := eq
    have ij := noOpen [] _ _ _ _ _ rfl rfl
    subst j
    congr 1
    apply ih _ _ h
    intro r z a b s t pa qb
    exact noOpen ((d,i)::r) z a b s t (by simp [pa]) (by simp [qb])

theorem multiplicity (paths : Finset (List (ℝ × V))) (internal : Finset ℝ)
    (order : ∀ p ∈ paths, (p.map Prod.fst).SortedLT)
    (sub : ∀ p ∈ paths, (p.map Prod.fst).toFinset ⊆ internal)
    (same : ∀ p ∈ paths, ∀ q ∈ paths, ∀ (r : List (ℝ × V)) (d : ℝ) (i j : V) s t,
      p = r ++ (d,i)::s → q = r ++ (d,j)::t → i = j) :
    paths.card ≤ 2^internal.card := by
  rw [← card_powerset]
  apply card_le_card_of_injOn (fun p => (p.map Prod.fst).toFinset)
  · exact fun p hp => mem_powerset.mpr (sub p hp)
  intro p hp q hq eq
  dsimp only at eq
  apply sameDepths p q (same p hp q hq)
  apply (order p hp).eq_of_mem_iff (order q hq)
  intro x
  exact (List.mem_toFinset.symm.trans (show x ∈ (p.map Prod.fst).toFinset ↔
    x ∈ (q.map Prod.fst).toFinset by rw [eq])).trans List.mem_toFinset

theorem occurrences (paths : Finset (List (ℝ × V))) (internal : Finset ℝ)
    (order : ∀ p ∈ paths, (p.map Prod.fst).SortedLT)
    (sub : ∀ p ∈ paths, (p.map Prod.fst).toFinset ⊆ internal)
    (same : ∀ p ∈ paths, ∀ q ∈ paths, ∀ (r : List (ℝ × V)) (d : ℝ) (i j : V) s t,
      p = r ++ (d,i)::s → q = r ++ (d,j)::t → i = j) :
    ∑ p ∈ paths, (p.length+1) ≤ 2^internal.card * (internal.card+1) := by
  calc
    _ ≤ ∑ _p ∈ paths, (internal.card+1) := by
      apply sum_le_sum
      intro p hp
      have e := card_le_card (sub p hp)
      rw [List.toFinset_card_of_nodup (order p hp).pairwise.nodup, List.length_map] at e
      exact Nat.add_le_add_right e 1
    _ = paths.card * (internal.card+1) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (multiplicity paths internal order sub same)

theorem shortBound (paths : Finset (List (ℝ × V))) (internal : Finset ℝ)
    (order : ∀ p ∈ paths, (p.map Prod.fst).SortedLT)
    (sub : ∀ p ∈ paths, (p.map Prod.fst).toFinset ⊆ internal)
    (same : ∀ p ∈ paths, ∀ q ∈ paths, ∀ (r : List (ℝ × V)) (d : ℝ) (i j : V) s t,
      p = r ++ (d,i)::s → q = r ++ (d,j)::t → i = j)
    (m : ℝ) (last : m ∈ internal)
    (prefixFree : ∀ p ∈ paths, ∀ q ∈ paths,
      (p.map Prod.fst).toFinset.erase m = (q.map Prod.fst).toFinset.erase m →
        (m ∈ (p.map Prod.fst).toFinset ↔ m ∈ (q.map Prod.fst).toFinset)) :
    paths.card ≤ 2^(internal.card-1) := by
  rw [← card_erase_of_mem last, ← card_powerset]
  apply card_le_card_of_injOn (fun p => (p.map Prod.fst).toFinset.erase m)
  · exact fun p hp => mem_powerset.mpr (erase_subset_erase _ (sub p hp))
  intro p hp q hq eq
  dsimp only at eq
  have e : (p.map Prod.fst).toFinset = (q.map Prod.fst).toFinset := by
    ext x
    by_cases h : x = m
    · subst x
      exact prefixFree p hp q hq eq
    simpa [h] using (show x ∈ (p.map Prod.fst).toFinset.erase m ↔
      x ∈ (q.map Prod.fst).toFinset.erase m by rw [eq])
  apply sameDepths p q (same p hp q hq)
  apply (order p hp).eq_of_mem_iff (order q hq)
  intro x
  exact (List.mem_toFinset.symm.trans (show x ∈ (p.map Prod.fst).toFinset ↔
    x ∈ (q.map Prod.fst).toFinset by rw [e])).trans List.mem_toFinset

end StemShift
