module

public import Bicomb.AllocationResidual
public import Bicomb.ShapeObstruction

@[expose] public noncomputable section

namespace Bicomb.Allocation

open scoped Classical

variable {p : Law} {x c s : Labels} {t u : Hierarchy}

/-- Signed error for one labelled survivor tree. -/
def pointError (p : Law) (x c : Labels) (t : Hierarchy) : ℝ :=
  mass p x (fun h => c ∈ h ∧ restrictTree h (x \ c) = t) -
    mass p x (fun h => c ∈ h) * p (x \ c) t

theorem zero_of_null (hp : ProbabilityLaw p) (hs : SamplingConsistent p)
    (hc : c ⊂ x) (ht : p (x \ c) t = 0) : pointError p x c t = 0 := by
  have hne := Finset.sdiff_nonempty.mpr hc.2
  have hx : x.Nonempty := hne.mono Finset.sdiff_subset
  rw [pointError, ht, mul_zero, sub_zero]
  apply le_antisymm _ (mass_bounds hp hx _).1
  rw [← ht, ← hs x _ hne Finset.sdiff_subset t]
  refine Finset.sum_le_sum fun h _ => ?_
  by_cases h₁ : c ∈ h <;> by_cases h₂ : restrictTree h (x \ c) = t <;>
    simp [h₁, h₂, (hp x hx).1 h]

theorem point_relabel (he : Exchangeable p) (hc : c ⊂ x)
    (ht : t ∈ (x \ c).powerset.powerset)
    (σ : Equiv.Perm ℕ) (hσ : (x \ c).image σ = x \ c)
    (hu : t.image (Finset.image σ) = u) : pointError p x c t = pointError p x c u := by
  have hne := Finset.sdiff_nonempty.mpr hc.2
  have hx : x.Nonempty := hne.mono Finset.sdiff_subset
  obtain ⟨π, hπx, hπc, hπs, hπ⟩ := combine hc.1 hc.1 rfl rfl (Equiv.refl ℕ) σ (by simp) hσ
  have htπ : t.image (Finset.image π) = u := by
    rw [← hu]
    refine Finset.image_congr fun a ha => Finset.image_congr fun i hi => hπ i ?_
    exact Finset.mem_powerset.mp (Finset.mem_powerset.mp ht ha) hi
  have hm := joint_image (c := c) (s := x \ c) he hx π t
  have hv := he (x \ c) hne t π
  rw [hπx, hπc, hπs, htπ] at hm
  rw [hπs, htπ] at hv
  rw [pointError, pointError, hm, hv]

/-- With at most four survivors the root event separates the possible shapes. -/
theorem small_orbit {l r l' r' : List ℕ} (ht : Represents s t l r)
    (hu : Represents s u l' r') (hne : s.Nonempty) (hs : s.card ≤ 4)
    (hb : branching s t ↔ branching s u) :
    ∃ σ : Equiv.Perm ℕ, s.image σ = s ∧ t.image (Finset.image σ) = u := by
  by_cases h : branching s t
  · have h₁ := (branching_iff ht).mp h
    have h₂ := (branching_iff hu).mp (hb.mp h)
    have e₁ := ht.size
    have e₂ := hu.size
    exact ht.same_size hu (by omega)
  · exact ht.one_orbit hu hne h (mt hb.mpr h)

theorem small_shape (hp : ProbabilityLaw p) (hne : s.Nonempty) (hn : s.card ≤ 4)
    (ht : p s t ≠ 0) : ∃ w ∈ histories s, tree w = t := by
  have h : Binary s t := by_contra fun e => ht ((hp s hne).2.1 _ e)
  refine (bicomb_or_giraffe h).resolve_right ?_
  rintro ⟨σ,hsub,_⟩
  have b := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ σ.injective,show fiveLabels.card = 5 by decide] at b
  omega

theorem point_orbit (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p)
    (hc : c ⊂ x) (hn : (x \ c).card ≤ 4) (ht : p (x \ c) t ≠ 0)
    (hu : branching (x \ c) u ↔ branching (x \ c) t) :
    pointError p x c u = 0 ∨ pointError p x c u = pointError p x c t := by
  by_cases hz : p (x \ c) u = 0
  · exact Or.inl (zero_of_null hp hs hc hz)
  have hne := Finset.sdiff_nonempty.mpr hc.2
  obtain ⟨_, _, ht'⟩ := (history_iff_represents _ _).mp (small_shape hp hne hn ht)
  obtain ⟨_, _, hu'⟩ := (history_iff_represents _ _).mp (small_shape hp hne hn hz)
  obtain ⟨σ, hσ, e⟩ := small_orbit hu' ht' hne hn hu
  exact Or.inr (point_relabel he hc hu'.subset σ hσ e)

end Bicomb.Allocation
