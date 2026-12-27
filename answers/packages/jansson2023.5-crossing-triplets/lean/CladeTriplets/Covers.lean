module
public import CladeTriplets.Defs
@[expose] public noncomputable section
namespace CladeTriplets
open scoped Classical
open Finset
variable {n : ℕ} {T S : Tree n} {U V A B H : Clade n} {a b c : Fin n}

theorem Tree.chain (T : Tree n) (u : U ∈ T.nodes) (v : V ∈ T.nodes)
    (x : a ∈ U) (y : a ∈ V) : U ⊆ V ∨ V ⊆ U :=
  by
    rcases T.laminar U u V v with p|p|p
    · exact .inl p
    · exact .inr p
    exact (disjoint_left.mp p x y).elim

theorem Tree.under (T : Tree n) (u : U ∈ T.nodes) (v : V ∈ T.nodes)
    (x : a ∈ U) (y : a ∈ V) (r : U.card ≤ V.card) : U ⊆ V := by
  rcases T.chain u v x y with h|h
  · exact h
  exact (eq_of_subset_of_card_le h r).symm.subset

theorem least_spec (T : Tree n) (i : U.Nonempty) (strict : Bool)
    (d : strict = true → U ≠ univ) :
    let C := leastCover T U strict
    (C ∈ T.nodes ∧ U ⊆ C ∧ (strict = true → U ≠ C)) ∧
    ∀ V, (V ∈ T.nodes ∧ U ⊆ V ∧ (strict = true → U ≠ V)) → C ⊆ V := by
  unfold leastCover
  dsimp only
  split
  next h => exact h.choose_spec
  next h =>
    exfalso
    apply h
    let G := T.nodes.filter fun V => U ⊆ V ∧ (strict = true → U ≠ V)
    obtain ⟨C,j,l⟩ := exists_min_image G card
      ⟨univ,mem_filter.mpr ⟨T.root_mem,subset_univ _,d⟩⟩
    obtain ⟨a,m⟩ := i
    obtain ⟨u,v,g⟩ := mem_filter.mp j
    refine ⟨C,⟨u,v,g⟩,?_⟩
    rintro V ⟨k,p,q⟩
    exact T.under u k (v m) (p m) (l V (mem_filter.mpr ⟨k,p,q⟩))

theorem cover_node (T : Tree n) (i : U.Nonempty) : cover T U ∈ T.nodes :=
  (least_spec T i false (by simp)).1.1

theorem sub_cover (T : Tree n) (i : U.Nonempty) : U ⊆ cover T U :=
  (least_spec T i false (by simp)).1.2.1

theorem cover_le (i : U.Nonempty) (v : V ∈ T.nodes) : cover T U ⊆ V ↔ U ⊆ V :=
  ⟨fun h => (sub_cover T i).trans h,fun h =>
    (least_spec T i false (by simp)).2 V ⟨v,h,by simp⟩⟩

theorem parent_node (T : Tree n) (i : U.Nonempty) (d : U ≠ univ) : parent T U ∈ T.nodes :=
  (least_spec T i true (fun _ => d)).1.1

theorem sub_parent (T : Tree n) (i : U.Nonempty) (d : U ≠ univ) : U ⊂ parent T U :=
  Finset.ssubset_iff_subset_ne.mpr ⟨(least_spec T i true (fun _ => d)).1.2.1,
    (least_spec T i true (fun _ => d)).1.2.2 rfl⟩

theorem parent_le (i : U.Nonempty) (v : V ∈ T.nodes) (h : U ⊂ V) : parent T U ⊆ V :=
  (least_spec T i true (fun _ e => (ssubset_def.mp h).2 (by rw [e];exact subset_univ _))).2 V
    ⟨v,(Finset.ssubset_iff_subset_ne.mp h).1,fun _ => (Finset.ssubset_iff_subset_ne.mp h).2⟩

theorem child_info (m : H ∈ children T U) :
    H ∈ T.nodes ∧ H ⊂ U ∧ parent T H = U := by
  obtain ⟨h,g,k⟩ := mem_filter.mp m
  exact ⟨h,k ▸ sub_parent T (T.inhabited_nodes _ h) g,k⟩

theorem child_unique (m : A ∈ children T U) (j : B ∈ children T U)
    (x : a ∈ A) (y : a ∈ B) : A = B := by
  have l {H V} (k : H ∈ children T U) (g : V ∈ children T U) (h : H ⊆ V) : H = V := by
    obtain ⟨q,_,d⟩ := child_info k
    obtain ⟨r,b,_⟩ := child_info g
    by_contra ne
    have w := parent_le (T.inhabited_nodes _ q) r (Finset.ssubset_iff_subset_ne.mpr ⟨h,ne⟩)
    rw [d] at w
    exact (ssubset_def.mp b).2 w
  exact (T.chain (child_info m).1 (child_info j).1 x y).elim (l m j) (fun w => (l j m w).symm)

theorem child_of (v : U ∈ T.nodes) (x : a ∈ U) (r : 1 < U.card) :
    ∃ H ∈ children T U, a ∈ H := by
  let G := T.nodes.filter fun V => V ⊂ U ∧ a ∈ V
  have w : {a} ⊂ U := ssubset_def.mpr ⟨singleton_subset_iff.mpr x,fun m =>
    r.not_ge (by simpa using card_le_card m)⟩
  obtain ⟨H,h,l⟩ := exists_max_image G card
    ⟨{a},mem_filter.mpr ⟨T.leaf_mem _,w,by simp⟩⟩
  obtain ⟨i,j,k⟩ := mem_filter.mp h
  have d : H ≠ univ := fun e => (ssubset_def.mp j).2 (by rw [e];exact subset_univ _)
  have q := T.inhabited_nodes _ i
  have p := parent_le q v j
  refine ⟨H,mem_filter.mpr ⟨i,d,?_⟩,k⟩
  by_contra ne
  have u := sub_parent T q d
  exact (card_lt_card u).not_ge (l _ (mem_filter.mpr ⟨parent_node T q d,
    Finset.ssubset_iff_subset_ne.mpr ⟨p,ne⟩,(ssubset_def.mp u).1 k⟩))

end CladeTriplets
