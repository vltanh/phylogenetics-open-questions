module

public import CorrelatedToB.Integral

@[expose] public noncomputable section

namespace CorrelatedToB

open Phylogenetics Phylogenetics.RootedNetwork Phylogenetics.NMSC
open Allman2023 Finset Filter Topology
open scoped Classical

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
  {N : RootedNetwork V E X}

variable {k j : E} {D : Set E} {θ : MetricData E}

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- `lem:affine` Fixing the only variable choice gives a deterministic parent assignment. -/
theorem replace_parent (hN : N.IsPhylogenetic) (c : N.ParentChoice) (hc : D ⊆ N.deletedArcs c)
    (hk : k ≠ j) (ht : N.graph.target j = N.graph.target k) (hd : k ∉ D)
    (hp : ∀ f, N.graph.target f = N.graph.target k → f ∉ D → f = k ∨ f = j)
    (θ : MetricData E) :
    ∃ c' : N.ParentChoice, insert j D ⊆ N.deletedArcs c' ∧
      (N.choiceMetric θ c).withPair k j 1 = N.choiceMetric θ c' := by
  let v : {w // w ≠ N.root} := ⟨N.graph.target k,hN.target_ne_root k⟩
  let c' : N.ParentChoice := Function.update c v ⟨k,rfl⟩
  have hv : (c' v).val = k := by simp [c']
  have away (f) (hf : N.graph.target f ≠ N.graph.target k) :
      f ∈ N.deletedArcs c' ↔ f ∈ N.deletedArcs c := by
    have hn (h : N.graph.target f ≠ N.root) :
        (⟨N.graph.target f,h⟩ : {w // w ≠ N.root}) ≠ v :=
      fun he => hf (congrArg Subtype.val he)
    simp only [deletedArcs,Set.mem_ofPred_eq,c',Function.update_of_ne (hn _)]
  have other (f) (hf : N.graph.target f = N.graph.target k) (hn : f ≠ k) :
      f ∈ N.deletedArcs c' :=
    mem_deletedArcs_of_ne (v := v) hf (by rwa [hv])
  refine ⟨c',?_,?_⟩
  · rintro f (rfl|hf)
    · exact other _ ht hk.symm
    by_cases he : N.graph.target f = N.graph.target k
    · exact other f he (fun hh => hd (hh ▸ hf))
    exact (away f he).mpr (hc hf)
  refine congrArg₂ MetricData.mk rfl (funext fun f => ?_)
  change ((N.choiceMetric θ c).withPair k j 1).inheritance f = (N.choiceMetric θ c').inheritance f
  by_cases hfk : f = k
  · subst f
    rw [withPair_inheritance_left]
    have h := choiceMetric_inheritance_choice θ c' v
    rw [hv] at h
    exact h.symm
  by_cases hfj : f = j
  · subst f
    rw [withPair_inheritance_right hk,sub_self,choiceMetric_inheritance_of_mem θ (other j ht hfk)]
  rw [withPair_inheritance_of_ne hfk hfj]
  by_cases he : N.graph.target f = N.graph.target k
  · have hf : f ∈ D := by_contra fun hn => (hp f he hn).elim hfk hfj
    rw [choiceMetric_inheritance_of_mem θ (hc hf),choiceMetric_inheritance_of_mem θ (other f he hfk)]
  simp only [choiceMetric,away f he]

/-- `lem:affine` With a single variable parent pair only its local correlation matters. -/
theorem one_variable (c : N.ParentChoice)
    (ht : N.graph.target j = N.graph.target k) {ρ : V → ℝ} (hr : inRange ρ)
    (θ : MetricData E) (t : ℝ) :
    localCF N ρ ((N.choiceMetric θ c).withPair k j t) =
      nmscCF N ((N.choiceMetric θ c).withPair k j t) (ρ (N.graph.target k)) := by
  let η := (N.choiceMetric θ c).withPair k j t
  suffices h : localDist N η ρ = geneTreeDist N η (ρ (N.graph.target k)) by
    change displayCF (localDist N η ρ) unroot = _
    rw [h]
    rfl
  funext G
  unfold localDist localHistory geneTreeDist historyWeight
  refine sum_congr rfl fun bot _ => sum_congr rfl fun top _ => ?_
  refine congrArg (· * _) (congrArg (· * _) (prod_congr rfl fun u hu => ?_))
  by_cases h : u = N.graph.target k
  · rw [h]
  have ha (f) (hf : N.graph.target f = u) : η.inheritance f = (N.choiceMetric θ c).inheritance f :=
    withPair_inheritance_of_ne (fun he => h (hf.symm.trans (congrArg _ he)))
      (fun he => h (hf.symm.trans ((congrArg _ he).trans ht))) _
  let v : {w // w ≠ N.root} := ⟨u,(mem_erase.mp hu).1⟩
  rw [allocationFactor_congr_inheritance ha,allocationFactor_congr_inheritance ha]
  exact (allocationFactor_choiceMetric (hr u).1 θ c v _ _).trans
    (allocationFactor_choiceMetric (hr _).1 θ c v _ _).symm

theorem display_affine (hN : N.IsPhylogenetic) (ht : N.graph.target j = N.graph.target k)
    (θ : MetricData E) (t : ℝ) (s : QuartetTree X) :
    displaysCF N (θ.withPair k j t) s =
      t * displaysCF N (θ.withPair k j 1) s + (1 - t) * displaysCF N (θ.withPair k j 0) s := by
  let v : {w // w ≠ N.root} := ⟨N.graph.target k,hN.target_ne_root k⟩
  unfold displaysCF displayCF
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  by_cases h : Displays (N.displayedSides c) s
  · simp only [h, ↓reduceIte,choiceWeight]
    have he (x : ℝ) : ∏ u ∈ univ.erase v, (θ.withPair k j x).inheritance (c u).val =
        ∏ u ∈ univ.erase v, θ.inheritance (c u).val := by
      refine prod_congr rfl fun u hu => ?_
      have hn := (mem_erase.mp hu).1
      exact withPair_inheritance_of_ne
        (fun h => hn (Subtype.ext ((c u).property.symm.trans (congrArg _ h))))
        (fun h => hn (Subtype.ext ((c u).property.symm.trans ((congrArg _ h).trans ht)))) _
    rw [← mul_prod_erase _ _ (mem_univ v),← mul_prod_erase _
      (fun u => (θ.withPair k j 1).inheritance (c u).val) (mem_univ v),
      ← mul_prod_erase _ (fun u => (θ.withPair k j 0).inheritance (c u).val) (mem_univ v),he,he,he]
    unfold MetricData.withPair
    by_cases h₁ : (c v).val = k
    · simp only [h₁, ↓reduceIte]
      ring
    simp only [h₁, ↓reduceIte]
    by_cases h₂ : (c v).val = j <;> simp only [h₂, ↓reduceIte] <;> ring
  simp [h]

/-- `lem:affine` A parent pair reached by only one selected taxon gives affine interpolation. -/
theorem switch_affine (hN : N.IsPhylogenetic) (c : N.ParentChoice) (hc : D ⊆ N.deletedArcs c)
    (hk : k ≠ j) (ht : N.graph.target j = N.graph.target k)
    (hp : ∀ f, N.graph.target f = N.graph.target k → f ∉ D → f = k ∨ f = j)
    (s : QuartetTree X) (a : X)
    (ho : ∀ x ∈ s.taxa, x ≠ a → ¬ N.ReachesOff D (N.graph.target k) (N.leaf x))
    (θ : MetricData E) (m : Mode V) (t : ℝ) :
    factors N m ((N.choiceMetric θ c).withPair k j t) s =
      t * factors N m ((N.choiceMetric θ c).withPair k j 1) s +
      (1 - t) * factors N m ((N.choiceMetric θ c).withPair k j 0) s := by
  cases m with
  | display => exact display_affine hN ht _ t s
  | coalescent ρ =>
    simp only [factors]
    simp_rw [one_variable c ht (ρ := fun v => (ρ v).val) (fun v => (ρ v).property)]
    exact nmscCF_withPair hN (isNormalized_choiceMetric hN θ c) (ρ _).property.1
      (fun f hf => choiceMetric_inheritance_of_mem θ (hc hf)) hk ht hp s a ho t

end CorrelatedToB
