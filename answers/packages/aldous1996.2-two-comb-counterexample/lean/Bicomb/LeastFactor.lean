module

public import Bicomb.LeastWitness
public import Bicomb.Branching

@[expose] public noncomputable section

namespace Bicomb
open scoped Classical

variable {p : Law} {x a c s : Labels}

private def inside (a c : Labels) (h : Hierarchy) : Prop :=
  ∃ v ∈ h, a ⊆ v ∧ v ⊆ c

/-- The least clade of a lies in c precisely when a survives as a clade
on the sample consisting of a and all tips outside c. -/
private theorem inside_iff {h : Hierarchy} (hb : Binary x h)
    (ha : a.Nonempty) (hac : a ⊆ c) :
    inside a c h ↔ a ∈ restrictTree h (a ∪ (x \ c)) := by
  rw [restrictTree, Finset.mem_filter, Finset.mem_image, and_iff_left ha]
  constructor
  · rintro ⟨v, hv, hav, hvc⟩
    refine ⟨v, hv, ?_⟩
    have hd := Finset.disjoint_of_subset_left hvc (Finset.disjoint_sdiff (t := x))
    rw [Finset.inter_union_distrib_left, Finset.inter_eq_right.mpr hav,
      Finset.disjoint_iff_inter_eq_empty.mp hd, Finset.union_empty]
  · rintro ⟨v, hv, he⟩
    refine ⟨v, hv, he ▸ Finset.inter_subset_left, ?_⟩
    intro i hi
    by_contra hn
    have hm : i ∈ x \ c := Finset.mem_sdiff.mpr ⟨Growth.below hb hv hi, hn⟩
    exact hn (hac (he ▸ Finset.mem_inter.mpr ⟨hi, Finset.mem_union_right _ hm⟩))

private theorem project_inside (hp : ProbabilityLaw p) (hsam : SamplingConsistent p)
    (hg : ∀ y, y ⊆ x → a ⊂ y → Eliminate p y a) (ha : a.Nonempty) (hac : a ⊆ c) (hcx : c ⊂ x)
    (hs : s.Nonempty) (hsc : s ⊆ x \ c) (f : Hierarchy → Prop) :
    mass p x (fun h => inside a c h ∧ f (restrictTree h s)) =
      mass p x (inside a c) * mass p s f := by
  let t := a ∪ (x \ c)
  have ht : t.Nonempty := ha.mono Finset.subset_union_left
  have htx : t ⊆ x := Finset.union_subset (hac.trans hcx.1) Finset.sdiff_subset
  have hx := ht.mono htx
  have hst : s ⊆ t := hsc.trans Finset.subset_union_right
  have hrem : t \ a = x \ c := Finset.union_sdiff_cancel_left
    (Finset.disjoint_of_subset_left hac Finset.disjoint_sdiff)
  have hsa : s ⊆ t \ a := hrem.symm ▸ hsc
  have hat : a ⊂ t := ⟨Finset.subset_union_left, Finset.sdiff_nonempty.mp (hs.mono hsa)⟩
  have e := project_clade hsam (hg t htx hat) hs hsa f
  rw [← mass_sample hsam ht htx, ← mass_sample hsam ht htx] at e
  simp only [nested_restriction _ hst] at e
  have h₁ := hp.mass_congr_binary hx
    (q := fun h => inside a c h ∧ f (restrictTree h s))
    (r := fun h => a ∈ restrictTree h t ∧ f (restrictTree h s))
    (fun _ hb => and_congr_left' (inside_iff hb ha hac))
  have h₂ := hp.mass_congr_binary hx (q := inside a c) (r := fun h => a ∈ restrictTree h t)
    (fun _ hb => inside_iff hb ha hac)
  rw [h₁, h₂, e]

private theorem inside_sum (hp : ProbabilityLaw p) (ha : a.Nonempty) (hax : a ⊆ x)
    (c : Labels) (f : Hierarchy → Prop) :
    mass p x (fun h => inside a c h ∧ f h) =
      ∑ d ∈ c.powerset, mass p x (fun h => leastOf a d h ∧ f h) := by
  unfold mass
  rw [Finset.sum_comm (s := c.powerset)]
  refine Finset.sum_congr rfl fun h _ => ?_
  by_cases hb : Binary x h
  · obtain ⟨d, hd⟩ := Growth.least_clade hb hax ha
    change leastOf a d h at hd
    have he : inside a c h ↔ d ⊆ c := by
      constructor
      · rintro ⟨v, hv, hav, hvc⟩
        exact (hd.2.2 v hv hav).trans hvc
      · exact fun hs => ⟨d, hd.1, hd.2.1, hs⟩
    by_cases hs : d ⊆ c
    · rw [Finset.sum_eq_single_of_mem d (Finset.mem_powerset.mpr hs) (by
        intro v _ hne
        have hn : ¬ leastOf a v h := fun hv => hne (leastOf_unique hv hd)
        simp [hn])]
      simp [he, hs, hd]
    · rw [Finset.sum_eq_zero (by
        intro v hv
        have hn : ¬ leastOf a v h := fun hv' =>
          hs (leastOf_unique hv' hd ▸ Finset.mem_powerset.mp hv)
        simp [hn])]
      simp [he, hs]
  · simp [(hp x (ha.mono hax)).2.1 h hb]

/-- Conditioning on the full leaf set of the least clade of a designated group
does not bias any nonempty sample outside that leaf set. -/
theorem project_least_at (hp : ProbabilityLaw p) (hsam : SamplingConsistent p)
    (hg : ∀ y, y ⊆ x → a ⊂ y → Eliminate p y a) (ha : a.Nonempty) (hcx : c ⊂ x)
    (hs : s.Nonempty) (hsc : s ⊆ x \ c) (f : Hierarchy → Prop) :
    mass p x (fun h => leastOf a c h ∧ f (restrictTree h s)) =
      mass p x (leastOf a c) * mass p s f := by
  induction c using Finset.strongInductionOn with
  | _ c ih =>
    by_cases hac : a ⊆ c
    · have hax := hac.trans hcx.1
      have uncond := inside_sum hp ha hax c (fun _ => True)
      simp only [and_true] at uncond
      have joint := project_inside hp hsam hg ha hac hcx hs hsc f
      rw [inside_sum hp ha hax c (fun h => f (restrictTree h s)), uncond, Finset.sum_mul,
        ← Finset.sum_erase_add _ _ (Finset.mem_powerset_self c),
        ← Finset.sum_erase_add _ (fun d => mass p x (leastOf a d) * mass p s f)
          (Finset.mem_powerset_self c)] at joint
      have proper : (∑ d ∈ c.powerset.erase c,
          mass p x (fun h => leastOf a d h ∧ f (restrictTree h s))) =
          ∑ d ∈ c.powerset.erase c, mass p x (leastOf a d) * mass p s f := by
        refine Finset.sum_congr rfl fun d hd => ?_
        obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hd
        have hdc := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hm, hne⟩
        exact ih d hdc (lt_trans hdc hcx)
          (hsc.trans (Finset.sdiff_subset_sdiff_right _ hdc.1))
      rw [proper] at joint
      exact add_left_cancel joint
    · have hn (h : Hierarchy) : ¬ leastOf a c h := fun he => hac he.2.1
      simp [mass, hn]

theorem project_least (hp : ProbabilityLaw p) (hsam : SamplingConsistent p)
    (hg : AllElimination p) (ha : a.Nonempty) (hcx : c ⊂ x)
    (hs : s.Nonempty) (hsc : s ⊆ x \ c) (f : Hierarchy → Prop) :
    mass p x (fun h => leastOf a c h ∧ f (restrictTree h s)) =
      mass p x (leastOf a c) * mass p s f :=
  project_least_at hp hsam (fun y _ hay => hg y a ha hay) ha hcx hs hsc f

theorem least_factor (hp : ProbabilityLaw p) (hsam : SamplingConsistent p)
    (hg : AllElimination p) (ha : a.Nonempty) (hcx : c ⊂ x) (f : Hierarchy → Prop) :
    mass p x (fun h => leastOf a c h ∧ f (restrictTree h (x \ c))) =
      mass p x (leastOf a c) * mass p (x \ c) f :=
  project_least hp hsam hg ha hcx (Finset.sdiff_nonempty.mpr hcx.2) (Finset.Subset.refl _) f

end Bicomb
