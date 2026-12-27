module

public import TreeThresholds.SpectrumDefs
public import TreeThresholds.Canonical

set_option autoImplicit false

@[expose] public section

namespace TreeThresholdsDraft.Proof
open Finset Relation

variable {X : Type*} [DecidableEq X] [Fintype X] {i : Input X} {N : Family X}
    {U : Finset (Label X)} {p q : Label X} {μ : Profile X}

lemma domain_mem : p ∈ domain i ↔ Support i p := by
  classical
  simp [domain]

lemma spectrum_mem : μ ∈ spectrum N U ↔ Shape U μ ∧ ∃ n, Allows N U μ n := by
  classical
  simp [spectrum]

lemma domain_shape : Admissible i μ ↔
    Shape (domain i) μ ∧ Tests i (fun p q => μ p ⊆ μ q) := by
  constructor
  · intro h
    exact ⟨⟨fun _ => domain_mem.mpr (supported_single _ _),
      fun _ hp => h.endpoints _ (domain_mem.mp hp),h.leaves,
      fun _ hq _ hp => h.closed _ (domain_mem.mp hq) _ (domain_mem.mp hp)⟩,h.tests⟩
  rintro ⟨h,t⟩
  exact ⟨fun _ hp => h.ends _ (domain_mem.mpr hp),h.fixed,
    fun _ hq _ hp => h.close _ (domain_mem.mpr hq) _ (domain_mem.mpr hp),t⟩

lemma allows_iff {n : ℕ} : Allows N (domain i) μ n ↔ ∃ C l G, N n G ∧ G.Local i μ C l := by
  have h : (fun p => p ∈ domain i) = Support i := funext fun _ => propext domain_mem
  unfold Allows
  rw [h]

/-- `thm:spectrum` Class-dependent data separate from the comparisons in the query. -/
theorem spectrum_criterion (i : Input X) (N : Family X) :
    (∃ n G, N n G ∧ G.Realizes i) ↔
      Residual i ∧ ∃ μ ∈ spectrum N (domain i), Tests i (fun p q => μ p ⊆ μ q) := by
  rw [family_criterion]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨μ,h,n,k⟩
    obtain ⟨s,t⟩ := domain_shape.mp h
    exact ⟨μ,spectrum_mem.mpr ⟨s,n,allows_iff.mpr k⟩,t⟩
  rintro ⟨μ,h,t⟩
  obtain ⟨s,n,k⟩ := spectrum_mem.mp h
  exact ⟨μ,domain_shape.mpr ⟨s,t⟩,n,allows_iff.mp k⟩

/-- `thm:spectrum` A fixed leaf set has a class-specific witness bound. -/
theorem spectrum_bound (N : Family X) :
    ∃ B : ℕ, ∀ U μ, μ ∈ spectrum N U → ∃ n ≤ B, Allows N U μ n := by
  classical
  let D := Finset (Label X) × Profile X
  have h (a : D) : ∃ n, a.2 ∈ spectrum N a.1 → Allows N a.1 a.2 n := by
    by_cases ha : a.2 ∈ spectrum N a.1
    · obtain ⟨n,hn⟩ := (spectrum_mem.mp ha).2
      exact ⟨n,fun _ => hn⟩
    exact ⟨0,fun k => (ha k).elim⟩
  choose n hn using h
  exact ⟨univ.sup n,fun U μ k => ⟨n (U,μ),le_sup (f:=n) (mem_univ _),hn _ k⟩⟩

end TreeThresholdsDraft.Proof
