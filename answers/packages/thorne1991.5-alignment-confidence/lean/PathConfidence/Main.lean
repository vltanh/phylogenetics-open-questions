module

public import PathConfidence.Defs

@[expose] public section

open scoped BigOperators

namespace PathConfidence

theorem equal_labeled_counts_equal_weight {E : Type} [DecidableEq E] (w : E → ℝ)
    (p q : List E) (h : ∀ e, p.count e = q.count e) : pathWeight w p = pathWeight w q := by
  have hm : (p : Multiset E) = (q : Multiset E) := Multiset.ext.mpr (by simpa using h)
  simpa [pathWeight] using congrArg (fun s : Multiset E => (s.map w).prod) hm

theorem quota_bounds (coverage : ℝ) (hc : coverage ≤ 1) (n : ℕ) :
    quota coverage n ≤ n ∧ coverage * (n : ℝ) ≤ quota coverage n := by
  constructor
  · exact Nat.ceil_le.mpr (mul_le_of_le_one_left (Nat.cast_nonneg n) hc)
  · exact Nat.le_ceil _

theorem grouped_coverage {P G : Type} [Fintype G] [DecidableEq G]
    (U A : Finset P) (group : P → G) (w : G → ℝ) (coverage : ℝ)
    (hw : ∀ g, 0 ≤ w g)
    (ha : ∀ g, quota coverage (fiber U group g).card ≤ (fiber A group g).card) :
    coverage * (∑ p ∈ U, w (group p)) ≤ ∑ p ∈ A, w (group p) := by
  rw [← Finset.sum_fiberwise' U group w, ← Finset.sum_fiberwise' A group w,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro g _
  simp only [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  have hq : (quota coverage (fiber U group g).card : ℝ) ≤ (fiber A group g).card := by
    exact_mod_cast ha g
  exact mul_le_mul_of_nonneg_right ((Nat.le_ceil _).trans hq) (hw g)

theorem conditional_path_coverage {P G E : Type} [Fintype G] [DecidableEq G] [DecidableEq E]
    (U A : Finset P) (group : P → G) (edges : P → List E) (w : E → ℝ)
    (coverage : ℝ) (hA : A ⊆ U)
    (hw : ∀ e, 0 ≤ w e)
    (hg : ∀ ⦃p q⦄, p ∈ U → q ∈ U → group p = group q →
      ∀ e, (edges p).count e = (edges q).count e)
    (ha : ∀ g, quota coverage (fiber U group g).card ≤ (fiber A group g).card)
    (ht : 0 < ∑ p ∈ U, pathWeight w (edges p)) :
    coverage ≤ (∑ p ∈ A, pathWeight w (edges p)) / (∑ p ∈ U, pathWeight w (edges p)) := by
  classical
  apply (le_div_iff₀ ht).mpr
  let mass (g : G) : ℝ :=
    if h : ∃ p ∈ U, group p = g then pathWeight w (edges h.choose) else 0
  have hm (g : G) : 0 ≤ mass g := by
    unfold mass
    split
    · apply List.prod_nonneg
      intro value hv
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hv
      exact hw e
    · exact le_rfl
  have he (p : P) (hp : p ∈ U) : mass (group p) = pathWeight w (edges p) := by
    have has : ∃ q ∈ U, group q = group p := ⟨p, hp, rfl⟩
    simp only [mass, dite_eq_left has]
    exact equal_labeled_counts_equal_weight w _ _ (hg has.choose_spec.1 hp has.choose_spec.2)
  have hu : (∑ p ∈ U, mass (group p)) = ∑ p ∈ U, pathWeight w (edges p) :=
    Finset.sum_congr rfl he
  have ha' : (∑ p ∈ A, mass (group p)) = ∑ p ∈ A, pathWeight w (edges p) :=
    Finset.sum_congr rfl (fun p hp => he p (hA hp))
  rw [← hu, ← ha']
  exact grouped_coverage U A group mass coverage hm ha

theorem projection_preserves_mass {P B : Type} [DecidableEq B]
    (U A : Finset P) (project : P → B) (mass : P → ℝ)
    (hA : A ⊆ U) (hm : ∀ p, 0 ≤ mass p) :
    (∑ p ∈ A, mass p) ≤ ∑ p ∈ U.filter (fun p => project p ∈ A.image project), mass p := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    exact Finset.mem_filter.mpr ⟨hA hp, Finset.mem_image_of_mem _ hp⟩
  · exact fun p _ _ => hm p

end PathConfidence
