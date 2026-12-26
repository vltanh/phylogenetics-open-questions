module

public import HDPermutation.Automaton

@[expose] public section

noncomputable section

open scoped Classical

namespace HDPermutation

open scoped BigOperators

theorem multiplicity_erase {L C : Type*} [DecidableEq L] [DecidableEq C]
    (typeOf : L → C) (A : Finset L) (a : L) (ha : a ∈ A) :
    multiplicity typeOf (A.erase a) = decrement (multiplicity typeOf A) (typeOf a) := by
  funext c
  by_cases hc : c = typeOf a
  · subst c
    simp [multiplicity, decrement, Finset.filter_erase, ha]
  · have hca : typeOf a ≠ c := Ne.symm hc
    simp [multiplicity, decrement, Finset.filter_erase, hc, hca]

theorem sum_by_types {L C : Type*} [DecidableEq L] [Fintype C] [DecidableEq C]
    (typeOf : L → C) (A : Finset L) (f : C → ℕ) :
    (∑ a ∈ A, f (typeOf a)) = ∑ c, multiplicity typeOf A c * f c := by
  classical
  have h := Finset.sum_fiberwise_of_maps_to'
    (s := A) (t := Finset.univ) (g := typeOf)
    (fun a _ => Finset.mem_univ (typeOf a)) f
  simpa [multiplicity, nsmul_eq_mul] using h.symm

/-- Exact equivalence of the grouped algorithm and exhaustive labelled branching. -/
theorem grouped_correct {L C Q : Type*} [DecidableEq L] [Fintype C] [DecidableEq C]
    (typeOf : L → C) (next : Q → C → Q) (gate : ℕ → C → Bool)
    (accept : Q → ℕ) (fuel : ℕ) (A : Finset L) (q : Q) :
    groupedCount next gate accept fuel (multiplicity typeOf A) q =
      labelledCount typeOf next gate accept fuel A q := by
  induction fuel generalizing A q with
  | zero => rfl
  | succ k ih =>
    rw [groupedCount, labelledCount]
    calc
      (∑ c, if gate (k + 1) c then
          multiplicity typeOf A c *
            groupedCount next gate accept k (decrement (multiplicity typeOf A) c) (next q c)
          else 0) =
          ∑ c, multiplicity typeOf A c *
            (if gate (k + 1) c then
              groupedCount next gate accept k (decrement (multiplicity typeOf A) c) (next q c)
            else 0) := by
              apply Finset.sum_congr rfl
              intro c _
              split_ifs <;> simp
      _ = ∑ a ∈ A, if gate (k + 1) (typeOf a) then
          groupedCount next gate accept k
            (decrement (multiplicity typeOf A) (typeOf a)) (next q (typeOf a))
          else 0 := (sum_by_types typeOf A _).symm
      _ = ∑ a ∈ A, if gate (k + 1) (typeOf a) then
          labelledCount typeOf next gate accept k (A.erase a) (next q (typeOf a))
          else 0 := by
            apply Finset.sum_congr rfl
            intro a ha
            rw [← multiplicity_erase typeOf A a ha, ih]

/-- The unrestricted labelled sample space has exactly `n!` orders. -/
theorem labelled_total {L C Q : Type*} [DecidableEq L]
    (typeOf : L → C) (next : Q → C → Q) (n : ℕ)
    (A : Finset L) (q : Q) (hA : A.card = n) :
    labelledCount typeOf next (fun _ _ => true) (fun _ => 1) n A q = n.factorial := by
  induction n generalizing A q with
  | zero => rfl
  | succ n ih =>
      rw [labelledCount]
      simp only [Bool.true_eq, ↓reduceIte]
      have hterm : ∀ a ∈ A,
          labelledCount typeOf next (fun _ _ => true) (fun _ => 1)
            n (A.erase a) (next q (typeOf a)) = n.factorial := by
        intro a ha
        apply ih
        rw [Finset.card_erase_of_mem ha, hA]
        omega
      rw [Finset.sum_const_nat hterm, hA, Nat.factorial_succ]

theorem grouped_total {L C Q : Type*} [DecidableEq L] [Fintype C] [DecidableEq C]
    (typeOf : L → C) (next : Q → C → Q) (A : Finset L) (q : Q) :
    groupedCount next (fun _ _ => true) (fun _ => 1) A.card
      (multiplicity typeOf A) q = A.card.factorial := by
  rw [grouped_correct]
  exact labelled_total typeOf next A.card A q rfl

/-- Exact size of the unpruned multiplicity/automaton state box. -/
theorem state_box_card {C : Type*} [Fintype C] (m : C → ℕ) (r : ℕ) :
    Fintype.card (((c : C) → Fin (m c + 1)) × (Fin r → Memory)) =
      (∏ c, (m c + 1)) * 3 ^ r := by
  rw [Fintype.card_prod, column_memory_card]
  simp [Fintype.card_pi]

end HDPermutation
