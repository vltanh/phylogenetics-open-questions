module
public import CoreBounds.Defs

/-! # Exact min-plus optimization and safe weighted exclusions -/
@[expose] public section
namespace CoreBounds
open scoped BigOperators

 theorem minimum_le {α : Type*} [Fintype α] [Nonempty α] (f : α → ℚ) (a : α) :
    minimum f ≤ f a := by
  classical
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)

 theorem minimum_attained {α : Type*} [Fintype α] [Nonempty α] (f : α → ℚ) :
    ∃ a, f a = minimum f := by
  classical
  have h := Finset.min'_mem (Finset.univ.image f)
    (Finset.image_nonempty.mpr Finset.univ_nonempty)
  rcases Finset.mem_image.mp h with ⟨a, _, ha⟩
  exact ⟨a, ha⟩

 theorem minimum_mono {α : Type*} [Fintype α] [Nonempty α]
    (f g : α → ℚ) (h : ∀ a, f a ≤ g a) : minimum f ≤ minimum g := by
  obtain ⟨a, ha⟩ := minimum_attained g
  calc
    minimum f ≤ f a := minimum_le f a
    _ ≤ g a := h a
    _ = minimum g := ha

 theorem conditional_lower {ι : Type*} [Fintype ι]
    (center : Fin 3 → ℚ) (w : ι → Fin 4 → Fin 3 → ℚ) (p : CoreProfile ι) :
    conditionalBound center w p.central ≤ profileCost center w p := by
  classical
  refine add_le_add le_rfl ?_
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨e, he⟩ := p.admissible i
  have h := minimum_le (armCost w i p.central) e
  simpa only [armCost, he] using h

 theorem conditional_attained {ι : Type*} [Fintype ι]
    (center : Fin 3 → ℚ) (w : ι → Fin 4 → Fin 3 → ℚ) (t : Fin 3) :
    ∃ p : CoreProfile ι, p.central = t ∧
      profileCost center w p = conditionalBound center w t := by
  classical
  have he : ∀ i, ∃ e, armCost w i t e = minimum (armCost w i t) :=
    fun i => minimum_attained (armCost w i t)
  choose e he using he
  refine ⟨⟨t, fun i a => quintetCode t (e i) a, fun i => ⟨e i, fun _ => rfl⟩⟩,
    rfl, ?_⟩
  change center t + (∑ i, armCost w i t (e i)) =
    center t + (∑ i, minimum (armCost w i t))
  simp only [he]

 theorem four_core_lower {ι : Type*} [Fintype ι]
    (center : Fin 3 → ℚ) (w : ι → Fin 4 → Fin 3 → ℚ) (p : CoreProfile ι) :
    coreBound center w ≤ profileCost center w p := by
  exact le_trans (minimum_le (conditionalBound center w) p.central)
    (conditional_lower center w p)

 theorem four_core_attained {ι : Type*} [Fintype ι]
    (center : Fin 3 → ℚ) (w : ι → Fin 4 → Fin 3 → ℚ) :
    ∃ p : CoreProfile ι, profileCost center w p = coreBound center w := by
  obtain ⟨t, ht⟩ := minimum_attained (conditionalBound center w)
  obtain ⟨p, _, hp⟩ := conditional_attained center w t
  exact ⟨p, hp.trans ht⟩

 theorem normalized_nonnegative {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℚ) (a : α) : 0 ≤ normalized f a := by
  exact sub_nonneg.mpr (minimum_le f a)

 theorem normalization_identity {σ α : Type*} [Fintype σ] [Fintype α]
    [Nonempty α] (w : σ → α → ℚ) (p : σ → α) :
    totalCost w p = independentCost w + totalCost (fun q => normalized (w q)) p := by
  classical
  simp only [totalCost, independentCost, normalized, Finset.sum_sub_distrib]
  ring

 theorem exclusion_sound {ι σ : Type*} [Fintype ι] [Fintype σ]
    (center : Fin 3 → ℚ) (w : ι → Fin 4 → Fin 3 → ℚ)
    (p : CoreProfile ι) (remainder : σ → ℚ) (base budget : ℚ) (t : Fin 3)
    (hnonneg : ∀ q, 0 ≤ remainder q)
    (hfeasible : base + profileCost center w p + ∑ q, remainder q ≤ budget)
    (hcut : budget < base + conditionalBound center w t) : p.central ≠ t := by
  intro heq
  have hlow := conditional_lower center w p
  rw [heq] at hlow
  have hrem : 0 ≤ ∑ q, remainder q := Finset.sum_nonneg (fun q _ => hnonneg q)
  linarith

/-- A finite penalty above the residual budget represents a forbidden state
without infinities, retaining every budget-feasible assignment. -/
 theorem finite_penalty_excludes {σ : Type*} [Fintype σ] [DecidableEq σ]
    (cost : σ → ℚ) (budget : ℚ) (q : σ)
    (hnonneg : ∀ s, 0 ≤ cost s) (hpenalty : budget < cost q) :
    budget < ∑ s, cost s := by
  have h : cost q ≤ ∑ s, cost s :=
    Finset.single_le_sum (fun s _ => hnonneg s) (Finset.mem_univ q)
  exact lt_of_lt_of_le hpenalty h

/-- Exact optimization for a finite core topology set and independently chosen
insertion edges. The `Insertion` module proves simultaneous tree realization. -/
 theorem independent_insertions_exact {κ ι ε : Type*}
    [Fintype κ] [Nonempty κ] [Fintype ι] [Fintype ε] [Nonempty ε]
    (core : κ → ℚ) (localCost : ι → κ → ε → ℚ) :
    ∃ k : κ, ∃ e : ι → ε,
      (core k + ∑ i, localCost i k (e i)) =
        minimum (fun k => core k + ∑ i, minimum (localCost i k)) ∧
      ∀ k' (e' : ι → ε),
        minimum (fun k => core k + ∑ i, minimum (localCost i k)) ≤
          core k' + ∑ i, localCost i k' (e' i) := by
  classical
  obtain ⟨k, hk⟩ := minimum_attained (fun k => core k + ∑ i, minimum (localCost i k))
  have he : ∀ i, ∃ e, localCost i k e = minimum (localCost i k) := fun i => minimum_attained _
  choose e he using he
  refine ⟨k, e, ?_, ?_⟩
  · simpa only [he] using hk
  · intro k' e'
    apply le_trans (minimum_le (fun k => core k + ∑ i, minimum (localCost i k)) k')
    refine add_le_add le_rfl ?_
    exact Finset.sum_le_sum (fun i _ => minimum_le (localCost i k') (e' i))

end CoreBounds
