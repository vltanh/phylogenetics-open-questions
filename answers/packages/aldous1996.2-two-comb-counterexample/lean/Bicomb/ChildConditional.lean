module

public import Bicomb.ChildConsistency
public import Bicomb.AllocationSymmetry

@[expose] public noncomputable section

namespace Bicomb
open scoped Classical

variable {p q : Law} {v : ℕ → ℕ → ℝ} {a b x c : Labels}

theorem HasChildren.atom (hv : HasChildren p q v) (hp : ProbabilityLaw p)
    (hq : ProbabilityLaw q) (ha : a.Nonempty) (hb : b.Nonempty) (hd : Disjoint a b)
    (t u : Hierarchy) :
    mass p (a ∪ b) (fun h => a ∈ h ∧ b ∈ h ∧ restrictTree h a = t ∧ restrictTree h b = u) =
      v a.card b.card * q a t * q b u := by
  have hx := ha.mono (Finset.subset_union_left (s₂ := b))
  by_cases ht : Binary a t
  · by_cases hu : Binary b u
    · exact (fork_atom (fun hx hn => (hp _ hx).2.1 _ hn) ht hu hd).symm.trans
        (hv ht hu hd)
    rw [(hq b hb).2.1 _ hu,mul_zero]
    apply Finset.sum_eq_zero
    intro h _
    by_cases hbin : Binary (a ∪ b) h
    · have hne : restrictTree h b ≠ u := fun e => hu (e ▸ binary_restrict hbin Finset.subset_union_right hb)
      simp [hne]
    · simp [(hp _ hx).2.1 h hbin]
  rw [(hq a ha).2.1 _ ht,mul_zero,zero_mul]
  apply Finset.sum_eq_zero
  intro h _
  by_cases hbin : Binary (a ∪ b) h
  · have hne : restrictTree h a ≠ t := fun e => ht (e ▸ binary_restrict hbin Finset.subset_union_left ha)
    simp [hne]
  · simp [(hp _ hx).2.1 h hbin]

theorem sum_restriction (p : Law) (x s : Labels) (f : Hierarchy → Prop) :
    ∑ t ∈ s.powerset.powerset, mass p x (fun h => f h ∧ restrictTree h s = t) = mass p x f := by
  have e := joint_average p x s (fun _ => 1) f
  simp only [mul_one,expect,mul_ite,mul_zero] at e
  exact e.symm

theorem HasChildren.split_mass (hv : HasChildren p q v) (hp : ProbabilityLaw p)
    (hq : ProbabilityLaw q) (ha : a.Nonempty) (hb : b.Nonempty) (hd : Disjoint a b) :
    mass p (a ∪ b) (fun h => a ∈ h ∧ b ∈ h) = v a.card b.card := by
  have hqsum (s : Labels) (hs : s.Nonempty) :
      ∑ t ∈ s.powerset.powerset, q s t = 1 := by simpa only [mass,ite_true] using (hq s hs).2.2
  have h (t : Hierarchy) :
      mass p (a ∪ b) (fun h => (a ∈ h ∧ b ∈ h) ∧ restrictTree h a = t) =
        v a.card b.card * q a t := by
    rw [← sum_restriction p _ b]
    simp only [and_assoc,hv.atom hp hq ha hb hd,← Finset.mul_sum,hqsum _ hb,mul_one]
  rw [← sum_restriction p _ a,Finset.sum_congr rfl (fun t _ => h t),
    ← Finset.mul_sum,hqsum _ ha,mul_one]

theorem HasChildren.markov (hv : HasChildren p p v) (hp : ProbabilityLaw p) :
    MarkovBranching p := by
  intro x c hc hcx t u
  have hs := Finset.sdiff_nonempty.mpr hcx.2
  have e := hv.atom hp hp hc hs Finset.disjoint_sdiff t u
  rw [← hv.split_mass hp hp hc hs Finset.disjoint_sdiff,Finset.union_sdiff_of_subset hcx.1] at e
  exact e

/-- Probability of a prescribed unordered root split. -/
def rootProb (p : Law) (i j : ℕ) : ℝ :=
  mass p (Finset.range (i+j)) (fun h => Finset.range i ∈ h ∧
    Finset.range (i+j) \ Finset.range i ∈ h)

theorem root_prob_value (he : Exchangeable p) (ha : a.Nonempty) (hd : Disjoint a b) :
    rootProb p a.card b.card = mass p (a ∪ b) (fun h => a ∈ h ∧ b ∈ h) := by
  let x := Finset.range (a.card+b.card)
  have hx := ha.mono (Finset.subset_union_left (s₂ := b))
  obtain ⟨σ,hs⟩ := Equiv.Perm.exists_map_finset_eq (a ∪ b) x
    (by rw [Finset.card_union_of_disjoint hd,Finset.card_range])
  rw [Finset.map_eq_image] at hs
  change (a ∪ b).image σ = x at hs
  have hs' : a.image σ ⊆ x := hs ▸ Finset.image_mono σ Finset.subset_union_left
  obtain ⟨π,hx',hc,_⟩ := Allocation.change_group hs' (Finset.range_mono
    (show a.card ≤ a.card+b.card by omega)) (by rw [Finset.card_image_of_injective _ σ.injective,
      Finset.card_range])
  let τ := σ.trans π
  have ht : (a ∪ b).image τ = x := by
    rw [show (a ∪ b).image τ = ((a ∪ b).image σ).image π by rw [Finset.image_image]; rfl,hs,hx']
  have h₁ : a.image τ = Finset.range a.card := by rw [← hc,Finset.image_image]; rfl
  have h₂ : b.image τ = x \ Finset.range a.card := by
    rw [← ht,← h₁,← Finset.image_sdiff _ _ τ.injective,Finset.union_sdiff_left,
      Finset.sdiff_eq_self_of_disjoint hd.symm]
  have e := Allocation.mass_image he hx τ (fun h => a.image τ ∈ h ∧ b.image τ ∈ h)
  simp only [Allocation.clade_image] at e
  rw [ht,h₁,h₂] at e
  exact e

theorem MarkovBranching.children (hm : MarkovBranching p) (hp : ProbabilityLaw p)
    (he : Exchangeable p) : HasChildren p p (rootProb p) := by
  intro a b t u ht hu hd
  rw [root_prob_value he (Shape.tips ht) hd]
  exact hm.fork_mass (fun hx hn => (hp _ hx).2.1 _ hn) ht hu hd

end Bicomb
