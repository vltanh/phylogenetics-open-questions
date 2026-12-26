module

public import LineageMarginals.Certificate
public import LineageMarginals.PassDefs

@[expose] public noncomputable section

open Finset

namespace LineageMarginals

variable {N : Network} {S : Finset ℕ} {P : Finset Pin} {label : ℕ → ℕ}
  {mu : Marginals} {J : Junction} {i j v : ℕ} {x : Configuration}


variable {t : ℕ → Configuration} {w m loss : Table}

lemma support_fix {A B : Finset ℕ} (h : x ∈ support S A) (hs : A ⊆ B) :
    x.project B = x := by
  ext p
  exact proj_iff.trans ⟨And.left,fun hp => ⟨hp,hs (mem_product.mp (support_iff.mp h hp)).1⟩⟩

lemma enlarge_support {A B : Finset ℕ} (h : x ∈ support S A) (hs : A ⊆ B) :
    x ∈ support S B := by
  refine support_iff.mpr fun p hp => ?_
  have h' := mem_product.mp (support_iff.mp h hp)
  exact mem_product.mpr ⟨hs h'.1,h'.2⟩

lemma child_agree (hj : J.valid N) (ht : Coherent J S t) (h : (i,j) ∈ J.region.links)
    (hi : v ∈ J.region.set i) (hj' : v ∈ J.region.set j) :
    (t i).states v = (t j).states v := by
  obtain ⟨hj₁,rfl⟩ := link_parent hj h
  have hv : v ∈ J.separator j := by
    rw [Junction.separator,ite_eq_right (mem_erase.mp hj₁).1]
    exact mem_inter.mpr ⟨hj',hi⟩
  exact (project_state _ hv).symm.trans ((congrArg (fun x : Configuration => x.states v)
    (ht.2 j hj₁).symm).trans (project_state _ hv))

lemma bag_agree (hj : J.valid N) (ht : Coherent J S t) (hi : i ∈ J.region.ids)
    (hv : v ∈ J.region.set i) : (t (J.region.home v)).states v = (t i).states v := by
  have hn := hj.1.1 _ hi hv
  obtain ⟨hh,hs⟩ := hj.1.2.1 _ hn
  have hr := hj.2.1 v hn _ hh i hi (hs (mem_insert_self _ _)) hv
  clear hi hv
  induction hr with
  | refl => rfl
  | tail _ he ih =>
    rcases he with ⟨hu,hv,h|h⟩
    · exact ih.trans (child_agree hj ht h hu hv)
    exact ih.trans (child_agree hj ht h hv hu).symm

lemma glue_rows (hj : J.valid N) (ht : Coherent J S t) :
    ∃ z ∈ support S N.nodes, ∀ i ∈ J.region.ids, z.project (J.region.set i) = t i := by
  let z := (N.nodes ×ˢ S).filter fun p => p ∈ t (J.region.home p.1)
  refine ⟨z,support_iff.mpr (filter_subset _ _),?_⟩
  intro i hi
  ext ⟨v,s⟩
  rw [proj_iff]
  constructor
  · rintro ⟨hx,hv⟩
    exact states_iff.mp (by rw [← bag_agree hj ht hi hv]; exact states_iff.mpr (mem_filter.mp hx).2)
  intro hx
  have hp := mem_product.mp (support_iff.mp (ht.1 _ hi) hx)
  refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hj.1.1 _ hi hp.1,hp.2⟩,?_⟩,hp.1⟩
  exact states_iff.mp (by rw [bag_agree hj ht hi hp.1]; exact states_iff.mpr hx)

lemma restrict_rows (J : Junction) (hx : x ∈ support S N.nodes) :
    Coherent J S (fun i => x.project (J.region.set i)) := by
  refine ⟨fun _ _ => project_support hx _,fun i _ => ?_⟩
  exact (project_twice _ (sep_sub _ _)).trans (project_twice _ (sep_parent _ _)).symm

lemma local_to_global (hj : J.valid N) (hp : validPins N S P) (hx : x ∈ support S N.nodes)
    (h : ∀ i ∈ J.region.ids, localAllowed N label J.region P i (x.project (J.region.set i))) :
    legal N S label P x := by
  refine ⟨hx,?_,?_⟩
  · intro v hv
    obtain ⟨hi,hs⟩ := hj.1.2.1 _ hv
    exact valid_same (fun u hu => project_state _ (hs hu)) ((h _ hi).1 v hv rfl)
  intro p hpin
  obtain ⟨hi,hs⟩ := hj.1.2.1 _ (mem_sdiff.mp (hp _ hpin).1).1
  have h' := (h _ hi).2 p hpin rfl
  rwa [pinOK,project_state _ (hs (mem_insert_self _ _))] at h'

lemma price_legal (hj : J.region.coversScopes N) (hx : legal N S label P x) (B : ℚ) :
    totalRows J (priced N J.region label P B) (fun i => x.project (J.region.set i)) =
      globalCost N x := by
  rw [totalRows,← charge_total hj]
  exact sum_congr rfl fun i _ => ite_eq_left (allowable_restrict hj hx i)

lemma legal_below (hj : J.valid N) (hp : validPins N S P) (ht : Coherent J S t)
    {B : ℚ} (hb : 0 ≤ B) (h : totalRows J (priced N J.region label P B) t < B) :
    ∃ z, legal N S label P z ∧ (∀ i ∈ J.region.ids, z.project (J.region.set i) = t i) ∧
      (globalCost N z : ℚ) = totalRows J (priced N J.region label P B) t := by
  obtain ⟨z,hz,he⟩ := glue_rows hj ht
  have ha : legal N S label P z := by
    refine local_to_global hj hp hz fun i hi => ?_
    rw [he i hi]
    by_contra hf
    have h₀ (j : ℕ) (_ : j ∈ J.region.ids) : 0 ≤ priced N J.region label P B j (t j) := by
      unfold priced
      split
      · positivity
      exact hb
    have hk : priced N J.region label P B i (t i) = B := ite_eq_right hf
    exact h.not_ge (hk.symm.le.trans (single_le_sum h₀ hi))
  exact ⟨z,ha,he,(price_legal hj.1 ha B).symm.trans
    (sum_congr rfl fun i hi => congrArg (priced N J.region label P B i) (he i hi))⟩

lemma total_residual (hj : J.linkTree) (ht : Coherent J S t) (w m : Table) :
    totalRows J w t = m J.root ∅ + ∑ i ∈ J.region.ids, residual J w m i (t i) := by
  have he (i : ℕ) : residual J w m i (t i) =
      w i (t i) - (m i ((t i).project (J.separator i)) -
        ∑ j ∈ J.children i, m j ((t j).project (J.separator j))) := by
    have hf : (∑ j ∈ J.children i, m j ((t i).project (J.separator j))) =
        ∑ j ∈ J.children i, m j ((t j).project (J.separator j)) := by
      refine sum_congr rfl fun j h => congrArg (m j) ?_
      rw [← (child_iff.mp h).2]
      exact (ht.2 j (child_iff.mp h).1).symm
    rw [residual,rowValue,hf]
    ring
  rw [sum_congr rfl (fun i _ => he i),sum_sub_distrib,
    telescope hj (fun i => m i ((t i).project (J.separator i))),sep_root]
  unfold totalRows
  ring

end LineageMarginals
