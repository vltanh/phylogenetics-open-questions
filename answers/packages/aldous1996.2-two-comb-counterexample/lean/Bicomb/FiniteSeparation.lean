module

public import Bicomb.QuartetDirection
public import Bicomb.ChildPrefix
public import Bicomb.Witness
public import Bicomb.Parity
public import Bicomb.AllocationThreshold

@[expose] public noncomputable section

namespace Bicomb.Lift

open scoped Classical
open GroupElimination (fac)

variable {p : Law} {z : ℝ}

def AtEight (p : Law) (z : ℝ) : Prop :=
  ∀ x : Labels, x.card = 8 → ∀ t, p x t = yuleLaw x t + z * signed witness x t

theorem AtEight.joint (h : AtEight p z) (hp : ProbabilityLaw p)
    {x c : Labels} {t : Hierarchy} (ht : Binary x t) (hc : c.Nonempty)
    (hd : Disjoint x c) (hs : x.card + c.card = 8) :
    extensionMass p x c t = extensionMass yuleLaw x c t +
      z * (fac c.card * derivative c.card witness x t) := by
  have e := h (x ∪ c) ((Finset.card_union_of_disjoint hd).trans hs)
  rw [← cut_prob hp ht hd,← cut_prob yule_probability ht hd,
    ← cut_signed witness hc ht hd,← cut_mul z,← cut_add]
  exact cut_congr ht hd fun v _ => e v

theorem AtEight.seven (h : AtEight p z) (hp : ProbabilityLaw p)
    (hs : SamplingConsistent p) : SameThrough p yuleLaw 7 := by
  intro x hx hn t
  have h₁ : 7 ≤ (x ∪ Finset.range 7).card :=
    (Finset.card_range 7).symm.le.trans (Finset.card_le_card Finset.subset_union_right)
  obtain ⟨y,hxy,_,hy⟩ := Finset.exists_subsuperset_card_eq Finset.subset_union_left hn h₁
  have eq (u : Hierarchy) : p y u = yuleLaw y u := by
    by_cases hb : Binary y u
    · obtain ⟨i,hi⟩ := y.exists_notMem
      have e := h.joint hp hb (Finset.singleton_nonempty i)
        (Finset.disjoint_singleton_right.mpr hi) (by rw [hy,Finset.card_singleton])
      rw [extension_tip hp hs (Shape.tips hb) hi,extension_tip yule_probability yule_sampling
        (Shape.tips hb) hi, Finset.card_singleton,witness_one,mul_zero,mul_zero,add_zero] at e
      exact e
    rw [(hp _ (hx.mono hxy)).2.1 _ hb,yule_grounded.2 _ _ hb]
  rw [← hs y x hx hxy t,← yule_sampling y x hx hxy t]
  unfold mass
  exact Finset.sum_congr rfl fun u _ => by rw [eq u]

theorem AtEight.pairs (h : AtEight p z) (hp : ProbabilityLaw p)
    (e : SameThrough p yuleLaw 7) : PairsThrough p 8 := by
  intro x c hn hc hcx
  by_cases hn' : x.card ≤ 7
  · exact (e.groups yule_elimination).pairs _ _ hn' hc hcx
  have hne := Finset.card_pos.mp (show 0 < c.card by omega)
  have ht := yule_elimination x c hne hcx
  refine (elimination_of_joint hp hne hcx ht.1 ?_).2
  intro t hb
  have hs := Finset.card_sdiff_of_subset hcx.1
  have a := h.joint hp hb hne Finset.sdiff_disjoint (by omega)
  rw [hc,witness_pair,mul_zero,mul_zero,add_zero,extensionMass,extensionMass,
    Finset.sdiff_union_of_subset hcx.1,ht.2] at a
  rwa [e _ (Shape.tips hb) (by omega)]

theorem AtEight.quartet (h : AtEight p z) (hp : ProbabilityLaw p) (hz : 0 < z)
    (e : SameThrough p yuleLaw 7) {c : Labels} (hc : c.card = 4)
    (hd : Disjoint quartetLabels c) : ¬ Eliminate p (quartetLabels ∪ c) c := by
  intro hg
  have hne := Finset.card_pos.mp (show 0 < c.card by omega)
  have hq : quartetLabels.card = 4 := by decide
  have h₀ := yule_elimination _ _ hne (clade_proper (Shape.tips quartet_data.1) hd)
  let r := mass p (quartetLabels ∪ c) (fun u => c ∈ u) -
    mass yuleLaw (quartetLabels ∪ c) (fun u => c ∈ u)
  have eq (t : Hierarchy) (ht : Binary quartetLabels t) :
      r * yuleLaw quartetLabels t = z * (fac 4 * B.count quartetLabels t) := by
    have a := h.joint hp ht hne hd (by omega)
    rw [extension_elim hd hg,extension_elim hd h₀,e _ (Shape.tips ht) (by omega),
      hc,witness_four] at a
    unfold r
    rw [sub_mul]
    exact sub_eq_of_eq_add' a
  have m := Finset.sum_congr (s₁ := trees quartetLabels) rfl
    (fun t ht => eq t (mem_trees.mp ht))
  rw [← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,
    binary_total yule_probability (Shape.tips quartet_data.1),mul_one] at m
  have totalB : (∑ t ∈ trees quartetLabels, B.count quartetLabels t) = fac 4 := by
    change total B.count quartetLabels = _
    rw [B.total_count,hq,ite_eq_left (by rfl)]
  have b := eq balanced quartet_data.1
  rw [totalB] at m
  rw [classical_balanced.2,B_count] at b
  norm_num [fac,Nat.factorial] at m b
  linarith

end Bicomb.Lift

namespace Bicomb
open Lift

theorem early_pairs_iff {p : Law} (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (n : ℕ) (hn : n ≤ 7) :
    PairsThrough p n ↔ GroupsThrough p n := by
  refine ⟨fun h => (even_prefix_iff hp he hs n).mpr ?_,GroupsThrough.pairs⟩
  intro x c hx hc hev hcx
  by_cases h₂ : c.card = 2
  · exact h x c hx h₂ hcx
  have hpos := Finset.card_pos.mpr hc
  obtain ⟨k,hk⟩ := hev
  have hsub := Finset.card_sdiff_of_subset hcx.1
  exact Allocation.eliminate_of_root hp he hs hcx (by omega)
    (clade_positive hp he hs hc hcx.1) (rootError_small _ (by omega))

/-- Pair tests need not recover group tests at the same finite cutoff.
The family exists at every size and has every tree in its support. -/
theorem finite_pair_separation :
    ∃ p : Law, ProbabilityLaw p ∧ Exchangeable p ∧ SamplingConsistent p ∧ FullSupport p ∧
      SameThrough p yuleLaw 7 ∧ PairsThrough p 8 ∧
      (∃ x c : Labels, x.card = 8 ∧ c.card = 4 ∧ c ⊂ x ∧ ¬ Eliminate p x c) ∧
      ¬ GroupsThrough p 8 := by
  obtain ⟨δ,hd,h⟩ := yule_perturbation 8 (by decide) (signed witness) (signed_exch _)
    (fun x _ => signed_vanishes _ x) witness_total
  have hz : 0 < δ/2 := half_pos hd
  obtain ⟨p,hp,he,hs,hf,hw⟩ := h (δ/2) (by rw [abs_of_pos hz];linarith)
  have ha : AtEight p (δ/2) := hw
  have eq := ha.seven hp hs
  let c : Labels := {4,5,6,7}
  have hc : c.card = 4 := by decide
  have hd : Disjoint quartetLabels c := by decide
  have hcx := clade_proper (Shape.tips quartet_data.1) hd
  have hn : (quartetLabels ∪ c).card = 8 := by decide
  have hnq := ha.quartet hp hz eq hc hd
  exact ⟨p,hp,he,hs,hf,eq,ha.pairs hp eq,⟨_,_,hn,hc,hcx,hnq⟩,
    fun g => hnq (g _ _ hn.le (Finset.card_pos.mp (by omega)) hcx)⟩

end Bicomb
