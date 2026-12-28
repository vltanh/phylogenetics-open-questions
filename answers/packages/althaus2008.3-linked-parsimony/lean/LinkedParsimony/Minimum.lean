module

public import LinkedParsimony.Defs

set_option autoImplicit false

@[expose] public section

namespace LinkedParsimony
open scoped BigOperators

variable {A B I : Type*}

theorem minimum_le [Fintype A] [Nonempty A] (f : A → ℚ) (a : A) :
    minimum f ≤ f a := by
  classical
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)

theorem minimum_attained [Fintype A] [Nonempty A] (f : A → ℚ) :
    ∃ a, f a = minimum f := by
  classical
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp
    (Finset.min'_mem (Finset.univ.image f) (Finset.univ_nonempty.image f))
  exact ⟨a, ha⟩

theorem le_minimum [Fintype A] [Nonempty A] (f : A → ℚ) (z : ℚ)
    (h : ∀ a, z ≤ f a) : z ≤ minimum f := by
  obtain ⟨a, ha⟩ := minimum_attained f
  rw [← ha]
  exact h a

theorem minimum_congr [Fintype A] [Nonempty A] (f g : A → ℚ)
    (h : ∀ a, f a = g a) : minimum f = minimum g := by
  congr 1
  exact funext h

theorem minimum_add [Fintype A] [Nonempty A] (f : A → ℚ) (z : ℚ) :
    minimum (fun a => f a + z) = minimum f + z := by
  apply le_antisymm
  · obtain ⟨a, ha⟩ := minimum_attained f
    have h := minimum_le (fun a => f a + z) a
    simpa [ha] using h
  · apply le_minimum
    intro a
    exact add_le_add_left (minimum_le f a) z

theorem minimum_bool (f : Bool → ℚ) :
    minimum f = min (f false) (f true) := by
  apply le_antisymm
  · exact le_min (minimum_le f false) (minimum_le f true)
  · apply le_minimum
    intro a
    cases a
    · exact min_le_left _ _
    · exact min_le_right _ _

theorem minimum_pair [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (f : A → B → ℚ) :
    minimum (fun p : A × B => f p.1 p.2) = minimum (fun a => minimum (f a)) := by
  apply le_antisymm
  · obtain ⟨a, ha⟩ := minimum_attained (fun a => minimum (f a))
    obtain ⟨b, hb⟩ := minimum_attained (f a)
    have h := minimum_le (fun p : A × B => f p.1 p.2) (a, b)
    simpa [hb, ha] using h
  · apply le_minimum
    intro p
    exact (minimum_le (fun a => minimum (f a)) p.1).trans (minimum_le (f p.1) p.2)

theorem minimum_sum [Fintype I] [Fintype A] [Nonempty A]
    (f : I → A → ℚ) :
    minimum (fun x : I → A => ∑ i, f i (x i)) = ∑ i, minimum (f i) := by
  classical
  apply le_antisymm
  · choose a ha using fun i => minimum_attained (f i)
    have h := minimum_le (fun x : I → A => ∑ i, f i (x i)) a
    have hs : (∑ i, f i (a i)) = ∑ i, minimum (f i) :=
      Finset.sum_congr rfl (fun i _ => ha i)
    exact hs ▸ h
  · apply le_minimum
    intro x
    exact Finset.sum_le_sum (fun i _ => minimum_le (f i) (x i))

/-- Eliminate every ancestral state, retaining the complete switching history. -/
theorem column_elimination [Fintype I] [Fintype A] [Nonempty A]
    [Fintype B] [Nonempty B] (f : I → B → A → ℚ)
    (penalty : (I → B) → ℚ) :
    minimum (fun p : (I → B) × (I → A) =>
      (∑ i, f i (p.1 i) (p.2 i)) + penalty p.1) =
    minimum (fun s : I → B => (∑ i, minimum (f i (s i))) + penalty s) := by
  rw [minimum_pair (fun (s : I → B) (x : I → A) => (∑ i, f i (s i) (x i)) + penalty s)]
  apply minimum_congr
  intro s
  rw [minimum_add, minimum_sum]

/-- All topology choices and all their feasible finite histories are optimized. -/
theorem finite_global_optimum [Fintype A] [Nonempty A]
    [Fintype B] [Nonempty B] (score : A → B → ℚ) :
    ∃ a b, score a b = minimum (fun x => minimum (score x)) ∧
      ∀ a' b', score a b ≤ score a' b' := by
  obtain ⟨a, ha⟩ := minimum_attained (fun x => minimum (score x))
  obtain ⟨b, hb⟩ := minimum_attained (score a)
  refine ⟨a, b, hb.trans ha, ?_⟩
  intro a' b'
  rw [hb, ha]
  exact (minimum_le (fun x => minimum (score x)) a').trans (minimum_le (score a') b')

end LinkedParsimony
