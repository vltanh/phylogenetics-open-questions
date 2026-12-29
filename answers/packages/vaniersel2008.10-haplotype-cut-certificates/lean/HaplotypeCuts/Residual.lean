module

public import HaplotypeCuts.SolveDefs
public import HaplotypeCuts.Tables

@[expose] public section

namespace HaplotypeCuts

open Finset

variable {J : Type*} [Fintype J] {X : Vertices J} {S : Finset (Genotype J)}
  {d : Genotype J → Bool}

theorem unit_total (V X : Vertices J) :
    total (V.val.map unitPrice) X = (X ∩ V).card := by
  rw [total, Multiset.map_map, ← sum_eq_multiset_sum]
  calc
    _ = ∑ x ∈ V, if x ∈ X then 1 else 0 := by
      apply sum_congr rfl
      intro x _
      rw [Function.comp_apply, unitPrice, charge_tabulate]
      by_cases h : x ∈ X <;> simp [h]
    _ = _ := by rw [sum_ite_mem, inter_comm]; simp

variable [LinearOrder J]

theorem objective_fits (S : Finset (Genotype J)) (d : Genotype J → Bool) :
    Fits (support S) (phaseGraph S) (objective S d) := by
  intro t ht
  rcases Multiset.mem_add.mp ht with h | h
  · obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp h
    exact ⟨singleton_subset_iff.mpr hx, Or.inl (card_singleton x).le⟩
  obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.mp h
  refine ⟨phaseEdge_subset hg, ?_⟩
  have hle : (phaseEdge S g).card ≤ 2 := card_le_two
  by_cases h : (phaseEdge S g).card = 2
  · exact Or.inr (mem_filter.mpr ⟨mem_image_of_mem _ hg, h⟩)
  exact Or.inl (show (phaseEdge S g).card ≤ 1 by omega)

theorem objective_value (S : Finset (Genotype J)) (d : Genotype J → Bool) (X : Vertices J) :
    total (objective S d) X = (X ∩ support S).card +
      ∑ g ∈ S, if Meets (d g) (phaseEdge S g) (X ∩ phaseEdge S g) then 0
        else (support S).card + 1 := by
  rw [objective]
  dsimp only
  rw [total, Multiset.map_add, Multiset.sum_add, ← total, unit_total, Multiset.map_map,
    ← sum_eq_multiset_sum]
  simp only [Function.comp_apply, penalty, charge_tabulate]

theorem objective_feasible (bound : total (objective S d) X ≤ (support S).card) :
    ∀ g ∈ S, Meets (d g) (phaseEdge S g) (X ∩ phaseEdge S g) := by
  intro g hg
  rw [objective_value] at bound
  by_contra hn
  let f := fun g => if Meets (d g) (phaseEdge S g) (X ∩ phaseEdge S g)
    then 0 else (support S).card + 1
  have h : f g ≤ ∑ h ∈ S, f h := single_le_sum (fun _ _ => Nat.zero_le _) hg
  have h' : f g = (support S).card + 1 := ite_eq_right hn
  change _ + (∑ h ∈ S, f h) ≤ _ at bound
  omega

theorem objective_met (h : ∀ g ∈ S, Meets (d g) (phaseEdge S g) (X ∩ phaseEdge S g)) :
    total (objective S d) X = (X ∩ support S).card := by
  rw [objective_value, sum_eq_zero (fun g hg => ite_eq_left (h g hg)), add_zero]

theorem full_objective (S : Finset (Genotype J)) (d : Genotype J → Bool) :
    total (objective S d) (support S) = (support S).card := by
  rw [objective_met, inter_self]
  intro g hg
  rw [inter_eq_right.mpr (phaseEdge_subset hg)]
  exact ⟨⟨_, mem_insert_self ..⟩, fun _ => Subset.rfl⟩

theorem pays_forced (sp : Sparse S 2) (red : Reduced S) (pay : Pays S d X) :
    Perfect (support S) ∧
    ∀ g ∈ S, Meets (d g) (phaseEdge S g) (X ∩ phaseEdge S g) := by
  obtain ⟨P, hp, pay⟩ := pay
  have cover : Covers S P := by
    intro g hg
    obtain ⟨u, hu, v, hv, h, _⟩ := pay g hg
    exact ⟨u, hu, v, hv, h⟩
  refine ⟨hp.subset (support_subset cover hp sp red), ?_⟩
  intro g hg
  obtain ⟨u, hu, v, hv, res, hu', hv'⟩ := pay g hg
  have he : phaseEdge S g = {u, v} := by
    rcases forced_pair cover hp sp red hg hu hv res with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [phaseEdge_eq, h', h]
    rw [phaseEdge_eq, h', h, pair_comm]
  rw [he]
  refine ⟨⟨u, mem_inter.mpr ⟨hu', by simp⟩⟩, fun hd x hx => mem_inter.mpr ⟨?_, hx⟩⟩
  rcases mem_insert.mp hx with rfl | hx
  · exact hu'
  rw [mem_singleton.mp hx]
  exact hv' hd

theorem valid_met (perf : Perfect (support S))
    (h : ∀ g ∈ S, Meets (d g) (phaseEdge S g) (X ∩ phaseEdge S g)) :
    Valid S d ⟨support S, X⟩ := by
  refine ⟨perf, ?_⟩
  intro g hg
  obtain ⟨⟨x, hx⟩, both⟩ := h g hg
  obtain ⟨paid, mem⟩ := mem_inter.mp hx
  have a : reference S g ∈ phaseEdge S g := mem_insert_self ..
  have b : otherHaplotype g (reference S g) ∈ phaseEdge S g := by simp [phaseEdge_eq]
  have sub := phaseEdge_subset hg
  rcases mem_insert.mp mem with rfl | mem
  · exact ⟨_, sub a, _, sub b, reference_resolves S g, paid, fun hd =>
      (mem_inter.mp (both hd b)).1⟩
  rw [mem_singleton.mp mem] at paid
  exact ⟨_, sub b, _, sub a, (blend_symm _ _).trans (reference_resolves S g),
    paid, fun hd => (mem_inter.mp (both hd a)).1⟩

/-- `thm:residual` The residual solver rejects infeasible inputs or minimizes paid haplotypes. -/
theorem finish_exact (pick : Pick (Haplotype J)) (sp : Sparse S 2) (red : Reduced S)
    (d : Genotype J → Bool) : Exact S d (finish pick S d) := by
  unfold finish
  split
  · rename_i perf
    obtain ⟨sub, opt⟩ := minimize_correct pick (phaseGraph_narrow sp) (objective_fits S d)
    have ok := objective_feasible ((opt (support S)).trans (full_objective S d).le)
    refine ⟨valid_met perf ok, ?_⟩
    intro H pay
    have bound := opt H
    rw [objective_met ok, inter_eq_left.mpr sub,
      objective_met (pays_forced sp red pay).2] at bound
    exact bound.trans (card_le_card inter_subset_left)
  rename_i np
  exact fun H pay => np (pays_forced sp red pay).1

end HaplotypeCuts
