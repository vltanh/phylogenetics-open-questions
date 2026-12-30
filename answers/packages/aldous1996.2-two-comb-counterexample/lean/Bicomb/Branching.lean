module

public import Bicomb.Projection

@[expose] public noncomputable section

namespace Bicomb

open scoped Classical

variable {p : Law} {x c : Labels}

/-- A clade of size at least three has either a branching root or a unique
singleton child. The identity holds with an arbitrary additional event. -/
theorem branch_mass (hp : ProbabilityLaw p) (hx : x.Nonempty)
    (hc : 3 ≤ c.card) (f : Hierarchy → Prop) :
    mass p x (fun h => branchAt c h ∧ f h) =
      mass p x (fun h => c ∈ h ∧ f h) -
      ∑ i ∈ c, mass p x (fun h => (c ∈ h ∧ c.erase i ∈ h) ∧ f h) := by
  unfold mass
  rw [Finset.sum_comm (s := c), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  by_cases hb : Binary x h
  · by_cases he : c ∈ h ∧ f h
    · by_cases hs : ∃ i ∈ c, c.erase i ∈ h
      · obtain ⟨i, hi, hi'⟩ := hs
        have hn : ¬branchAt c h := fun a => a.2 i hi hi'
        rw [Finset.sum_eq_single_of_mem i hi (by
          intro j hj hj'
          have hj'' : c.erase j ∉ h := fun h' => hj' (erase_unique hb he.1 hc hj hi h' hi')
          simp [hj''])]
        simp [hn,he.1,he.2,hi']
      · have hu : ∀ i ∈ c, c.erase i ∉ h := by simpa using hs
        have ht : branchAt c h := ⟨he.1, hu⟩
        rw [Finset.sum_eq_zero (by intro i hi; simp [hu i hi])]
        simp [ht, he.1,he.2]
    · by_cases h' : c ∈ h
      · have hn : ¬f h := fun hf => he ⟨h', hf⟩
        simp [hn]
      · simp [branchAt,h']
  · simp [(hp x hx).2.1 h hb]

/-- Independence of a prescribed clade with no singleton child from its complement. -/
theorem branch_factor (hp : ProbabilityLaw p) (hsam : SamplingConsistent p)
    (hg : AllElimination p) (hcx : c ⊂ x) (hc : 3 ≤ c.card) (f : Hierarchy → Prop) :
    mass p x (fun h => branchAt c h ∧ f (restrictTree h (x \ c))) =
      mass p x (branchAt c) * mass p (x \ c) f := by
  have hne : c.Nonempty := Finset.card_pos.mp (by omega)
  have hx := hne.mono hcx.1
  have e := branch_mass hp hx hc (fun _ => True)
  simp only [and_true] at e
  rw [branch_mass hp hx hc (fun h => f (restrictTree h (x \ c))),
    eliminate_event (hg _ _ hne hcx) f, e, sub_mul, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun i hi => sister_factor hp hsam hg hcx hi (by omega) f

theorem mass_pos_iff (hp : ProbabilityLaw p) (hx : x.Nonempty) (f : Hierarchy → Prop) :
    0 < mass p x f ↔ ∃ h, 0 < p x h ∧ f h := by
  constructor
  · intro hm
    obtain ⟨h, _, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm.ne'
    by_cases hf : f h
    · exact ⟨h, ((hp x hx).1 h).lt_of_ne (Ne.symm (by simpa [hf] using hn)), hf⟩
    · simp [hf] at hn
  · rintro ⟨h, hpos, hf⟩
    have hb : Binary x h := by_contra fun hb => hpos.ne' ((hp x hx).2.1 h hb)
    refine Finset.sum_pos' (fun a _ => ?_) ⟨h, binary_clusters hb, ?_⟩
    · split
      · exact (hp x hx).1 _
      · exact le_rfl
    · simpa [hf] using hpos

end Bicomb
