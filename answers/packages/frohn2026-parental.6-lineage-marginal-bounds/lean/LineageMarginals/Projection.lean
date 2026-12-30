module

public import LineageMarginals.NativeRows

@[expose] public noncomputable section

open Finset

namespace LineageMarginals

variable {N : Network} {S : Finset ℕ} {R : Regions} {P : Finset Pin} {label : ℕ → ℕ}
  {mu : Marginals} {i j v : ℕ} {x : Configuration}


theorem binary_projection (N : Network) (hN : N.Binary) (S : Finset ℕ)
    (label : ℕ → ℕ) (P : Finset Pin) (hp : validPins N S P)
    (mu : Marginals) (hm : feasible N (factorRegions N) S label P mu) :
    (projectPPS N S mu).feasible N S label false ∧
      (∀ pin ∈ P, (projectPPS N S mu).a pin.1 pin.2.1 = if pin.2.2 then 1 else 0) ∧
      (projectPPS N S mu).objective N S = objective N (factorRegions N) S mu := by
  refine ⟨⟨?_,fun _ hv => node_capacity hm hv,(root_mass hm).le,?_,?_⟩,?_,
    objective_projection _ _ _⟩
  · intro v hv s _
    exact ⟨avg_unit hm (mem_sdiff.mp hv).1 (fun _ _ _ => ind_unit _ _),by simp⟩
  · intro v hv s _
    exact ⟨avg_unit hm (valid_internal hv) (fun _ _ _ => ind_unit _ _),by simp,change_bound hm hv s⟩
  · rintro ⟨i,v⟩ he hv
    obtain ⟨hu,heq⟩ := leaf_native hN hm he hv
    exact ⟨hu,by simp,positive_mass hm (arc_nodes he).1,heq.le⟩
  intro p h
  have hv := (mem_sdiff.mp (hp _ h).1).1
  simp only [projectPPS]
  rw [← avg_const hm hv (if p.2.2 then 1 else 0)]
  apply weighted_congr hm hv
  intro x hx hpos
  have he := (has_permission hm hv hx hpos).2 _ h rfl
  unfold pinOK at he
  simp [ind,he]

theorem factor_projection (N : Network) (hN : N.TreeChild) (S : Finset ℕ)
    (label : ℕ → ℕ) (_hc : ∀ v ∈ N.leaves, label v ∈ S)
    (P : Finset Pin) (hp : validPins N S P)
    (mu : Marginals) (hm : feasible N (factorRegions N) S label P mu) :
    ∃ p : PPS, p.feasible N S label false ∧
      (∀ pin ∈ P, p.a pin.1 pin.2.1 = if pin.2.2 then 1 else 0) ∧
      p.objective N S = objective N (factorRegions N) S mu := by
  exact ⟨_,binary_projection N hN.1 S label P hp mu hm⟩


end LineageMarginals
