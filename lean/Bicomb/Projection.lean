module

public import Bicomb.Classification
public import Bicomb.GrowthTree

@[expose] public noncomputable section

namespace Bicomb

open scoped Classical

variable {p : Law} {x s t c : Labels}

theorem nested_restriction (h : Hierarchy) (hst : s ⊆ t) :
    restrictTree (restrictTree h t) s = restrictTree h s := by
  ext a
  simp only [restrictTree, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨b, ⟨⟨d, hd, rfl⟩, _⟩, rfl⟩, hn⟩
    exact ⟨⟨d, hd, by rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hst]⟩, hn⟩
  · rintro ⟨⟨b, hb, rfl⟩, hn⟩
    exact ⟨⟨b ∩ t, ⟨⟨b, hb, rfl⟩, hn.mono (Finset.inter_subset_inter_left hst)⟩,
      by rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hst]⟩, hn⟩

theorem mass_sample (hsam : SamplingConsistent p) (hs : s.Nonempty) (hsx : s ⊆ x)
    (f : Hierarchy → Prop) :
    mass p x (fun h => f (restrictTree h s)) = mass p s f := by
  have e := sample_average hsam hs hsx (fun h => if f h then 1 else 0)
  simpa only [expect, mass, mul_ite, mul_one, mul_zero] using e

theorem eliminate_event (hg : Eliminate p x c) (f : Hierarchy → Prop) :
    mass p x (fun h => c ∈ h ∧ f (restrictTree h (x \ c))) =
      mass p x (fun h => c ∈ h) * mass p (x \ c) f := by
  have e := joint_average p x (x \ c) (fun h => if f h then 1 else 0) (fun h => c ∈ h)
  simp only [hg.2, mul_assoc, ← Finset.mul_sum] at e
  refine Eq.trans ?_ (Eq.trans e ?_)
  · refine Finset.sum_congr rfl fun h _ => ?_
    by_cases a : c ∈ h <;> by_cases b : f (restrictTree h (x \ c)) <;> simp [a,b]
  · simp only [mass, mul_ite, mul_one, mul_zero]

/-- Group elimination continues to hold on any nonempty subsample of the complement. -/
theorem project_clade (hsam : SamplingConsistent p) (hg : Eliminate p x c)
    (hs : s.Nonempty) (hsub : s ⊆ x \ c) (f : Hierarchy → Prop) :
    mass p x (fun h => c ∈ h ∧ f (restrictTree h s)) =
      mass p x (fun h => c ∈ h) * mass p s f := by
  have e := eliminate_event hg (fun h => f (restrictTree h s))
  rw [mass_sample hsam hs hsub] at e
  simpa only [nested_restriction _ hsub] using e

theorem clade_after_erase {h : Hierarchy} (hb : Binary x h)
    (hcx : c ⊆ x) {i : ℕ} (hi : i ∈ c) (hc : 2 ≤ c.card) :
    c.erase i ∈ restrictTree h (x.erase i) ↔ c ∈ h ∨ c.erase i ∈ h := by
  have hn : (c.erase i).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hi]; omega)
  have e (u : Labels) (hu : u ⊆ x) : u ∩ x.erase i = u.erase i := by
    ext a
    simp only [Finset.mem_inter, Finset.mem_erase]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, hu h.2⟩⟩
  rw [restrictTree, Finset.mem_filter, Finset.mem_image, and_iff_left hn]
  constructor
  · rintro ⟨u, hu, he⟩
    rw [e u (Growth.below hb hu)] at he
    by_cases h : i ∈ u
    · left
      rw [← Finset.insert_erase hi, ← he, Finset.insert_erase h]
      exact hu
    · right
      rw [← he, Finset.erase_eq_of_notMem h]
      exact hu
  · rintro (ha|ha)
    · exact ⟨_, ha, e _ hcx⟩
    · exact ⟨_, ha, by rw [e _ ((Finset.erase_subset _ _).trans hcx), Finset.erase_idem]⟩

theorem mass_intersection (p : Law) (x : Labels) (a b d : Hierarchy → Prop) :
    mass p x (fun h => (a h ∧ b h) ∧ d h) =
      mass p x (fun h => a h ∧ d h) + mass p x (fun h => b h ∧ d h) -
      mass p x (fun h => (a h ∨ b h) ∧ d h) := by
  simp only [mass, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  by_cases ha : a h <;> by_cases hb : b h <;> by_cases hd : d h <;> simp [ha,hb,hd]

theorem erasure_union (hp : ProbabilityLaw p) (hsam : SamplingConsistent p)
    (hcx : c ⊂ x) {i : ℕ} (hi : i ∈ c) (hc : 2 ≤ c.card)
    (f : Hierarchy → Prop) :
    mass p x (fun h => (c ∈ h ∨ c.erase i ∈ h) ∧ f (restrictTree h (x \ c))) =
      mass p (x.erase i) (fun h => c.erase i ∈ h ∧ f (restrictTree h (x \ c))) := by
  have hs := Finset.sdiff_nonempty.mpr hcx.2
  have hsub : x \ c ⊆ x.erase i := Finset.subset_erase.mpr
    ⟨Finset.sdiff_subset, fun h => (Finset.mem_sdiff.mp h).2 hi⟩
  rw [← mass_sample hsam (hs.mono hsub) (Finset.erase_subset i x)]
  apply hp.mass_congr_binary (hs.mono Finset.sdiff_subset)
  intro h hb
  rw [nested_restriction _ hsub, clade_after_erase hb hcx.1 hi hc]

/-- The event that i is a singleton child of the indicated clade factors
against every event on the complementary labels. -/
theorem sister_factor (hp : ProbabilityLaw p) (hsam : SamplingConsistent p)
    (hg : AllElimination p) (hcx : c ⊂ x) {i : ℕ} (hi : i ∈ c) (hc : 2 ≤ c.card)
    (f : Hierarchy → Prop) :
    mass p x (fun h => (c ∈ h ∧ c.erase i ∈ h) ∧ f (restrictTree h (x \ c))) =
      mass p x (fun h => c ∈ h ∧ c.erase i ∈ h) * mass p (x \ c) f := by
  have hs := Finset.sdiff_nonempty.mpr hcx.2
  have hce : (c.erase i).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hi]; omega)
  have rem : x.erase i \ c.erase i = x \ c := by
    ext a
    by_cases ha : a = i
    · simp [ha,hi]
    simp [ha]
  have he : c.erase i ⊂ x.erase i := by
    exact ⟨Finset.erase_subset_erase _ hcx.1, Finset.sdiff_nonempty.mp (rem.symm ▸ hs)⟩
  have he' : c.erase i ⊂ x := lt_of_le_of_lt (Finset.erase_subset _ _) hcx
  have left := eliminate_event (hg _ _ (show c.Nonempty from ⟨i, hi⟩) hcx) f
  have right := project_clade hsam (hg _ _ hce he') hs
    (Finset.sdiff_subset_sdiff_right _ (Finset.erase_subset _ _)) f
  have last := eliminate_event (hg _ _ hce he) f
  rw [rem] at last
  have e := erasure_union hp hsam hcx hi hc (fun _ => True)
  simp only [and_true] at e
  have d := mass_intersection p x (fun h => c ∈ h) (fun h => c.erase i ∈ h) (fun _ => True)
  simp only [and_true, e] at d
  rw [mass_intersection p x (fun h => c ∈ h) (fun h => c.erase i ∈ h)
    (fun h => f (restrictTree h (x \ c))), left, right, erasure_union hp hsam hcx hi hc f,
    last, d, sub_mul, add_mul]

end Bicomb
