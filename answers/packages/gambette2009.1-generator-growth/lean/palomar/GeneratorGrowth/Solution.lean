import GeneratorGrowth

noncomputable section

namespace GeneratorGrowthChallenge
open GeneratorGrowth Finset
attribute [local instance] Classical.propDecidable
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem source_dimensions {k : ℕ} {G : Raw V} (h : SourceGood k G) :
    arcs G + 1 = Fintype.card V + k ∧ Fintype.card V < 3 * k := by
  exact GeneratorGrowth.source_dimensions h

theorem source_ordering {k : ℕ} {G : Raw V} (hG : SourceGood k G) :
    ∃ P : Ordered V k, forget P.1.2 = G := by
  exact GeneratorGrowth.source_ordering hG

theorem ordered_rigidity {k : ℕ} {P : Ordered V k} (e : Equiv.Perm V)
    (ho : ∀ v j, (P.1.2 v j).map e = P.1.2 (e v) j) : e = Equiv.refl V := by
  exact GeneratorGrowth.ordered_rigidity e ho

theorem assignment_realization {A B : Type*} [Fintype A] [Fintype B]
    (capacity : B → ℕ) (f : A → B)
    (h : ∀ b, Fintype.card {a // f a = b} = capacity b) :
    ∃ E : A ≃ ((b : B) × Fin (capacity b)), ∀ a, (E a).1 = f a := by
  exact GeneratorGrowth.assignment_realization capacity f h

theorem assignment_count {A B : Type*} [Fintype A] [Fintype B]
    (capacity : B → ℕ) :
    Fintype.card (Assignments (A := A) capacity) ≤ (Fintype.card A).factorial := by
  exact GeneratorGrowth.assignment_count capacity

theorem source_count_by_vertices (k : ℕ) :
    Fintype.card (SourceClass V k) * (Fintype.card V).factorial ≤
      4 ^ Fintype.card V * (Fintype.card V + k - 1).factorial := by
  exact GeneratorGrowth.source_count_by_vertices (V := V) k

theorem generator_upper (k : ℕ) (hk : 1 ≤ k) : g k ≤ (256 * k) ^ k := by
  exact GeneratorGrowth.generator_upper k hk

theorem matching_source_good {q : ℕ} (π : Equiv.Perm (Fin (q + 2))) :
    SourceGood (q + 2) (matching π) := by
  exact GeneratorGrowth.matching_source_good π

theorem matching_iso_variants {q : ℕ} (π σ : Equiv.Perm (Fin (q + 2)))
    (h : GraphIso (matching π) (matching σ)) : σ ∈ variants π := by
  exact GeneratorGrowth.matching_iso_variants π σ h

theorem variants_card {q : ℕ} (π : Equiv.Perm (Fin (q + 2))) : (variants π).card ≤ 8 := by
  exact GeneratorGrowth.variants_card π

theorem generator_lower (k : ℕ) (hk : 2 ≤ k) : k.factorial ≤ 8 * g k := by
  exact GeneratorGrowth.generator_lower k hk

theorem generator_sandwich (k : ℕ) (hk : 2 ≤ k) :
    k.factorial ≤ 8 * g k ∧ g k ≤ (256 * k) ^ k := by
  exact GeneratorGrowth.generator_sandwich k hk

end GeneratorGrowthChallenge
