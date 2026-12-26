module
public import GeodesicSharing.Compress
@[expose] public noncomputable section
namespace GeodesicSharing
open scoped NNReal ENNReal Classical
open Finset

theorem fresh (X : Finset V) (N : ℕ) : ∃ W : Finset V, W.card = N ∧ Disjoint W X := by
  obtain ⟨S,t,k,h⟩ := X.finite_toSet.infinite_compl.exists_subset_ncard_eq N
  rw [Set.ncard_eq_toFinset_card S k] at h
  exact ⟨k.toFinset,h,disjoint_left.mpr fun x i => t (k.mem_toFinset.mp i)⟩

theorem name_space {α : Type} [Nonempty α] {X W : Finset V} (U : Finset α)
    (k : V → α) (inj : Set.InjOn k X) (s : U.card ≤ W.card) (d : Disjoint W X) :
    ∃ (n : α → V) (r : V → α),
      (∀ x ∈ X, n (k x) = x ∧ r x = k x) ∧
      (∀ u ∈ U, n u ∈ X ∪ W ∧ r (n u) = u) := by
  obtain ⟨m⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card U ≤ Fintype.card W from by simpa)
  let a : α → V := fun u => if i : u ∈ U then (m ⟨u,i⟩).val else ∅
  have ai : Set.InjOn a U := by
    intro u i v j h
    simp only [a,dite_eq_left (mem_coe.mp i),dite_eq_left (mem_coe.mp j)] at h
    exact congrArg Subtype.val (m.injective (Subtype.ext h))
  let n (u : α) := if u ∈ X.image k then Function.invFunOn k X u else a u
  let r (x : V) := if x ∈ X then k x else Function.invFunOn a U x
  have fix (x) (i : x ∈ X) : n (k x) = x ∧ r x = k x := by
    simp only [n,r,ite_eq_left (mem_image_of_mem k i),ite_eq_left i,and_true]
    exact inj.leftInvOn_invFunOn i
  refine ⟨n,r,fix,?_⟩
  intro u i
  by_cases b : u ∈ X.image k
  · obtain ⟨x,j,rfl⟩ := mem_image.mp b
    rw [(fix x j).1]
    exact ⟨mem_union_left _ j,(fix x j).2⟩
  have w : a u ∈ W := by simp only [a,dite_eq_left i];exact (m ⟨u,i⟩).property
  have j := disjoint_left.mp d w
  simp only [n,r,ite_eq_right b,ite_eq_right j]
  exact ⟨mem_union_right _ w,ai.leftInvOn_invFunOn i⟩

variable {x y z : V} {X : Finset V} {d : Dist}

theorem validMetric.diag (h : validMetric X d) (i : x ∈ X) : d x x = 0 :=
  (h.1 _ i _ i).mpr rfl

theorem validMetric.sym (h : validMetric X d) (i : x ∈ X) (j : y ∈ X) :
    d x y = d y x := h.2.1 _ i _ j

theorem validMetric.tri (h : validMetric X d) (i : x ∈ X) (j : y ∈ X) (k : z ∈ X) :
    d x z ≤ d x y + d y z := h.2.2 _ i _ j _ k

theorem validMetric.lt (h : validMetric X d) (i : x ∈ X) (j : y ∈ X) (n : x ≠ y) :
    0 < d x y := pos_iff_ne_zero.mpr (mt (h.1 _ i _ j).mp n)

abbrev Point := V → ℝ≥0

def place (X : Finset V) (d : Dist) (x : V) : Point := fun y => if y ∈ X then d x y else 0

theorem validMetric.inj (h : validMetric X d) : Set.InjOn (place X d) X := by
  intro x i y j k
  have u := congrFun k y
  simp only [place,ite_eq_left (mem_coe.mp j),h.diag j] at u
  exact (h.1 _ i _ j).mp u

end GeodesicSharing
