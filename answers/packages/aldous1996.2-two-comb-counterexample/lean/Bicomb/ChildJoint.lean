module

public import Bicomb.Offspring
public import Bicomb.AllocationPositive

@[expose] public noncomputable section

namespace Bicomb
open scoped Classical

variable {p q : Law} {v : ℕ → ℕ → ℝ} {a b c s x : Labels} {t u : Hierarchy}

def extensionMass (p : Law) (s c : Labels) (t : Hierarchy) : ℝ :=
  mass p (s ∪ c) (fun h => c ∈ h ∧ restrictTree h s = t)

theorem binary_total (hp : ProbabilityLaw p) (hs : s.Nonempty) :
    ∑ t ∈ trees s, p s t = 1 := by
  have e := (hp _ hs).2.2
  rw [mass_as_sum (hp _ hs).2.1] at e
  simpa using e

theorem extension_sum (hp : ProbabilityLaw p) (ht : Binary s t) (hd : Disjoint s c) :
    extensionMass p s c t = ∑ g ∈ trees c, ∑ i ∈ t, p (s ∪ c) (graft t c i g) := by
  have hx : (s ∪ c).Nonempty := (Shape.tips ht).mono Finset.subset_union_left
  rw [extensionMass,mass_as_sum (hp _ hx).2.1,graft_sum ht hd]

theorem extension_total (hp : ProbabilityLaw p) (hs : s.Nonempty) (hd : Disjoint s c) :
    ∑ t ∈ trees s, extensionMass p s c t = mass p (s ∪ c) (fun h => c ∈ h) := by
  have hx : (s ∪ c).Nonempty := hs.mono Finset.subset_union_left
  rw [mass_as_sum (hp _ hx).2.1,trees_fiber hs hd]
  exact Finset.sum_congr rfl fun t _ => mass_as_sum (hp _ hx).2.1 _

theorem clade_proper (hs : s.Nonempty) (hd : Disjoint s c) : c ⊂ s ∪ c := by
  obtain ⟨i,hi⟩ := hs
  exact ⟨Finset.subset_union_right, fun h => Finset.disjoint_left.mp hd hi
    (h (Finset.mem_union_left _ hi))⟩

theorem extension_elim (hd : Disjoint s c) (hg : Eliminate p (s ∪ c) c)
    (t : Hierarchy) :
    extensionMass p s c t = mass p (s ∪ c) (fun h => c ∈ h) * p s t := by
  have h := hg.2 t
  rwa [Finset.union_sdiff_right,Finset.sdiff_eq_self_of_disjoint hd] at h

theorem extension_tip (hp : ProbabilityLaw p) (hs : SamplingConsistent p)
    (hn : s.Nonempty) {i : ℕ} (hi : i ∉ s) (t : Hierarchy) :
    extensionMass p s {i} t = p s t := by
  have hd := Finset.disjoint_singleton_right.mpr hi
  have h := tip_joint hp hs (clade_proper hn hd) t
  rwa [Finset.union_sdiff_right,Finset.sdiff_eq_self_of_disjoint hd] at h

theorem extension_leaf (hp : ProbabilityLaw p) {i : ℕ} (c : Labels) :
    extensionMass p {i} c {{i}} = mass p ({i} ∪ c) (fun h => c ∈ h) := by
  refine hp.mass_congr_binary (by simp) fun _ hb => ?_
  rw [Shape.restrict_tip hb (i := i) (by simp)]
  simp

/-- Condition on whether the deleted clade is above the survivor root,
inside its first branch or inside its second branch. -/
theorem HasChildren.joint (hv : HasChildren p q v) (hp : ProbabilityLaw p)
    (hq : ProbabilityLaw q) (ht : Binary a t) (hu : Binary b u) (hab : Disjoint a b)
    (hc : c.Nonempty) (hd : Disjoint (a ∪ b) c) :
    extensionMass p (a ∪ b) c (fork a b t u) =
      v c.card (a.card+b.card) * q (a ∪ b) (fork a b t u) +
      v (a.card+c.card) b.card * extensionMass q a c t * q b u +
      v a.card (b.card+c.card) * q a t * extensionMass q b c u := by
  have hj := Binary.node ht hu hab
  obtain ⟨ha,hb⟩ := Finset.disjoint_union_left.mp hd
  rw [extension_sum hp hj hd,extension_sum hq ht ha,extension_sum hq hu hb]
  let z := v c.card (a.card+b.card) * q (a ∪ b) (fork a b t u)
  have e : z = ∑ g ∈ trees c, z*q c g := by
    rw [← Finset.mul_sum,binary_total hq hc,mul_one]
  conv_rhs => lhs; lhs; change z; rw [e]
  rw [Finset.mul_sum,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g hg => ?_
  have hg' := mem_trees.mp hg
  conv_lhs => arg 1; rw [fork]
  rw [Finset.sum_insert (root_notMem_children ht hu hab),
    Finset.sum_union (child_disjoint ht hu hab),graft_root hj,
    show p (a ∪ b ∪ c) (fork (a ∪ b) c (fork a b t u) g) =
      z*q c g by
        rw [Shape.fork_comm,Finset.union_comm (a ∪ b) c,hv hg' hj hd.symm,
          Finset.card_union_of_disjoint hab]
        unfold z
        ring,← add_assoc]
  congr 1
  · congr 1
    rw [Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [graft_left ht hu hab hi,show a ∪ b ∪ c = a ∪ c ∪ b by ac_rfl,
      hv (binary_graft ht hg' ha hi) hu (Finset.disjoint_union_left.mpr ⟨hab,hb.symm⟩),
      Finset.card_union_of_disjoint ha]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [graft_right ht hu hab hi,Finset.union_assoc,
      hv ht (binary_graft hu hg' hb hi) (Finset.disjoint_union_right.mpr ⟨hab,ha⟩),
      Finset.card_union_of_disjoint hb]

end Bicomb
