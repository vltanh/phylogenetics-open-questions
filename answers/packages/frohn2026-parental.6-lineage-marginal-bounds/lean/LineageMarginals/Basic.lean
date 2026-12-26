module

public import LineageMarginals.Defs

@[expose] public noncomputable section

open Finset

namespace LineageMarginals

variable {N : Network} {S : Finset ℕ} {R : Regions} {P : Finset Pin} {label : ℕ → ℕ}
  {mu : Marginals} {i j v : ℕ} {x : Configuration}


lemma parent_iff : i ∈ N.parents v ↔ (i,v) ∈ N.arcs := by
  simp [Network.parents]

lemma arc_nodes (h : (i,v) ∈ N.arcs) : i ∈ N.nodes ∧ v ∈ N.nodes := by
  constructor
  · exact mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨_,h,rfl⟩))
  exact mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨_,h,rfl⟩))

lemma root_node (N : Network) : N.root ∈ N.nodes := mem_insert_self _ _

lemma scope_nodes (h : v ∈ N.nodes) : scope N v ⊆ N.nodes := by
  exact insert_subset h (fun _ hv => (arc_nodes (parent_iff.mp hv)).1)

lemma factor_covers (N : Network) : (factorRegions N).coversScopes N := by
  refine ⟨fun _ h => scope_nodes h,fun _ h => ⟨h,Subset.rfl⟩,?_⟩
  exact fun _ h => mem_product.mp (mem_filter.mp h).1

lemma support_iff {B : Finset ℕ} : x ∈ support S B ↔ x ⊆ B ×ˢ S := mem_powerset

lemma states_iff {s : ℕ} : s ∈ x.states v ↔ (v,s) ∈ x := by
  simp [Configuration.states]

lemma proj_iff {B : Finset ℕ} {t : Arc} :
    t ∈ x.project B ↔ t ∈ x ∧ t.1 ∈ B := mem_filter

lemma states_sub {B : Finset ℕ} (h : x ∈ support S B) (v : ℕ) : x.states v ⊆ S :=
  fun _ hs => (mem_product.mp ((support_iff.mp h) (states_iff.mp hs))).2

lemma project_support {B : Finset ℕ} (h : x ∈ support S B) (A : Finset ℕ) :
    x.project A ∈ support S A := by
  refine support_iff.mpr ?_
  intro p hp
  obtain ⟨hx,hp⟩ := proj_iff.mp hp
  exact mem_product.mpr ⟨hp,(mem_product.mp (support_iff.mp h hx)).2⟩

lemma project_state (x : Configuration) {B : Finset ℕ} (h : v ∈ B) :
    (x.project B).states v = x.states v := by
  ext s
  simp only [states_iff,proj_iff,h,and_true]

lemma project_twice (x : Configuration) {A B : Finset ℕ} (h : A ⊆ B) :
    (x.project B).project A = x.project A := by
  ext p
  simp only [proj_iff]
  exact ⟨fun h' => ⟨h'.1.1,h'.2⟩,fun h' => ⟨⟨h'.1,h h'.2⟩,h'.2⟩⟩

lemma charge_same {x y : Configuration}
    (h : ∀ u ∈ scope N v, x.states u = y.states u) : charge N x v = charge N y v := by
  have h' : (N.parents v).biUnion x.states = (N.parents v).biUnion y.states :=
    biUnion_congr rfl (fun u hu => h u (mem_insert_of_mem hu))
  simp only [charge,h',h _ (mem_insert_self _ _)]

lemma valid_same {x y : Configuration} (h : ∀ u ∈ scope N v, x.states u = y.states u)
    (hv : validNode N label x v) : validNode N label y v := by
  have h' : (∑ u ∈ N.parents v, (x.states u).card) = ∑ u ∈ N.parents v, (y.states u).card :=
    sum_congr rfl (fun u hu => congrArg Finset.card (h u (mem_insert_of_mem hu)))
  simp only [validNode,h',h _ (mem_insert_self _ _)] at hv
  exact hv

lemma has_permission (hm : feasible N R S label P mu) (hi : i ∈ R.ids)
    (hx : x ∈ support S (R.set i)) (hpos : 0 < mu i x) :
    localAllowed N label R P i x :=
  by_contra fun hn => hpos.ne' ((hm.2.1 i hi x hx).2 hn)

lemma weighted_congr (hm : feasible N R S label P mu) (hi : i ∈ R.ids)
    {f g : Configuration → ℚ}
    (he : ∀ x ∈ support S (R.set i), 0 < mu i x → f x = g x) :
    ∑ x ∈ support S (R.set i), mu i x * f x =
      ∑ x ∈ support S (R.set i), mu i x * g x := by
  refine sum_congr rfl fun x hx => ?_
  rcases (hm.2.1 i hi x hx).1.eq_or_lt with h|h
  · rw [← h,zero_mul,zero_mul]
  rw [he x hx h]

lemma weighted_le (hm : feasible N R S label P mu) (hi : i ∈ R.ids)
    {f g : Configuration → ℚ}
    (he : ∀ x ∈ support S (R.set i), 0 < mu i x → f x ≤ g x) :
    ∑ x ∈ support S (R.set i), mu i x * f x ≤
      ∑ x ∈ support S (R.set i), mu i x * g x := by
  refine sum_le_sum fun x hx => ?_
  rcases (hm.2.1 i hi x hx).1.eq_or_lt with h|h
  · rw [← h,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (he x hx h) h.le

end LineageMarginals
