module

public import LineageMarginals.Lift
public import LineageMarginals.Native

@[expose] public noncomputable section

open Finset

namespace LineageMarginals

variable {N : Network} {S : Finset ℕ} {P : Finset Pin} {label : ℕ → ℕ}
  {mu : Marginals} {J : Junction} {i j v : ℕ} {x : Configuration}


lemma root_id (hj : J.linkTree) : J.root ∈ J.region.ids := hj.1

lemma parent_id (hj : J.linkTree) (hi : i ∈ J.region.ids.erase J.root) :
    J.parent i ∈ J.region.ids := (hj.2.1 i hi).1

lemma deeper (hj : J.linkTree) (hi : i ∈ J.region.ids.erase J.root) :
    J.depth (J.parent i) < J.depth i := (hj.2.1 i hi).2

lemma link_in (hj : J.valid N) (hi : i ∈ J.region.ids.erase J.root) :
    (J.parent i,i) ∈ J.region.links :=
  hj.2.2.2.2.symm ▸ mem_image.mpr ⟨i,hi,rfl⟩

lemma link_parent (hj : J.valid N) (h : (i,j) ∈ J.region.links) :
    j ∈ J.region.ids.erase J.root ∧ J.parent j = i := by
  rw [hj.2.2.2.2] at h
  obtain ⟨k,hk,h⟩ := mem_image.mp h
  obtain ⟨he,rfl⟩ := Prod.mk.inj h
  exact ⟨hk,he⟩

lemma child_iff : j ∈ J.children i ↔ j ∈ J.region.ids.erase J.root ∧ J.parent j = i :=
  mem_filter

lemma child_id (h : j ∈ J.children i) : j ∈ J.region.ids :=
  (mem_erase.mp (child_iff.mp h).1).2

lemma child_deeper (hj : J.linkTree) (h : j ∈ J.children i) : J.depth i < J.depth j := by
  rw [← (child_iff.mp h).2]
  exact deeper hj (child_iff.mp h).1

lemma sep_sub (J : Junction) (i : ℕ) : J.separator i ⊆ J.region.set i := by
  rw [Junction.separator]
  split
  · exact empty_subset _
  exact inter_subset_left

lemma sep_parent (J : Junction) (i : ℕ) : J.separator i ⊆ J.region.set (J.parent i) := by
  rw [Junction.separator]
  split
  · exact empty_subset _
  exact inter_subset_right

lemma child_sum (hj : J.linkTree) (f : ℕ → ℚ) :
    ∑ i ∈ J.region.ids, ∑ j ∈ J.children i, f j =
      ∑ j ∈ J.region.ids.erase J.root, f j :=
  sum_fiberwise_of_maps_to (g:=J.parent) (fun _ h => parent_id hj h) f

lemma telescope (hj : J.linkTree) (f : ℕ → ℚ) :
    ∑ i ∈ J.region.ids, (f i - ∑ j ∈ J.children i, f j) = f J.root := by
  rw [sum_sub_distrib,child_sum hj,← add_sum_erase _ f (root_id hj),add_sub_cancel_right]

lemma sep_avg (hj : J.valid N) (h : consistent J.region S mu)
    (hi : i ∈ J.region.ids.erase J.root) (f : Configuration → ℚ) :
    avg J.region S mu i (fun x => f (x.project (J.separator i))) =
      avg J.region S mu (J.parent i) (fun x => f (x.project (J.separator i))) := by
  rw [Junction.separator,ite_eq_right (mem_erase.mp hi).1,inter_comm]
  exact (link_expect h (link_in hj hi) f).symm

lemma sep_root (J : Junction) (x : Configuration) : x.project (J.separator J.root) = ∅ := by
  simp [Junction.separator,Configuration.project]

lemma avg_root (hj : J.valid N) (hm : feasible N J.region S label P mu)
    (m : ℕ → Configuration → ℚ) :
    avg J.region S mu J.root (fun x => m J.root (x.project (J.separator J.root))) =
      m J.root ∅ := by
  simp only [sep_root]
  exact avg_const hm (root_id hj.2.2) _

lemma avg_sub (R : Regions) (S : Finset ℕ) (mu : Marginals) (i : ℕ)
    (f g : Configuration → ℚ) :
    avg R S mu i (fun x => f x - g x) = avg R S mu i f - avg R S mu i g := by
  simp only [avg,mul_sub,sum_sub_distrib]

lemma potential_ineq (hj : J.valid N) (hm : feasible N J.region S label P mu)
    (m : ℕ → Configuration → ℚ) (hi : i ∈ J.region.ids)
    (h : ∀ x ∈ support S (J.region.set i), 0 < mu i x →
      m i (x.project (J.separator i)) ≤
        (localCost N J.region i x : ℚ) + ∑ j ∈ J.children i, m j (x.project (J.separator j))) :
    avg J.region S mu i (fun x => m i (x.project (J.separator i))) -
      (∑ j ∈ J.children i, avg J.region S mu j (fun x => m j (x.project (J.separator j)))) ≤
      avg J.region S mu i (fun x => localCost N J.region i x) := by
  have hsum : ∑ j ∈ J.children i, avg J.region S mu j (fun x => m j (x.project (J.separator j))) =
      ∑ j ∈ J.children i, avg J.region S mu i (fun x => m j (x.project (J.separator j))) := by
    refine sum_congr rfl fun j h => ?_
    rw [sep_avg hj hm.2.2 (child_iff.mp h).1,(child_iff.mp h).2]
  rw [hsum,avg_sum _ _ _ _ _ (fun j x => m j (x.project (J.separator j))),← avg_sub]
  apply weighted_le hm hi
  intro x hx hp
  exact sub_le_iff_le_add.mpr (h x hx hp)

theorem separator_potential_certificate (J : Junction) (N : Network) (hj : J.valid N)
    (S : Finset ℕ) (label : ℕ → ℕ) (P : Finset Pin) (mu : Marginals)
    (hm : feasible N J.region S label P mu) (message : ℕ → Configuration → ℚ)
    (hmsg : ∀ i ∈ J.region.ids, ∀ x ∈ support S (J.region.set i), 0 < mu i x →
      message i (x.project (J.separator i)) ≤
        (localCost N J.region i x : ℚ) +
        ∑ j ∈ J.children i, message j (x.project (J.separator j))) :
    message J.root ∅ ≤ objective N J.region S mu := by
  rw [← avg_root hj hm message,← telescope hj.2.2
    (fun i => avg J.region S mu i (fun x => message i (x.project (J.separator i))))]
  exact sum_le_sum fun i hi => potential_ineq hj hm message hi (hmsg i hi)


end LineageMarginals
