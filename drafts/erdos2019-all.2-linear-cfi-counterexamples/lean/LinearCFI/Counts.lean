import LinearCFI.Connectivity

namespace LinearCFI
open scoped BigOperators
variable {m : ℕ}
set_option maxRecDepth 10000
set_option maxHeartbeats 0

def localNeighbours (l r c : Bool) (s : Fin 10) : Finset (Fin 10) :=
  Finset.univ.filter (LocalAdj l r c s)

def PortExit (l r : Bool) (s : Fin 10) : Prop :=
  (l=false ∧ (s=4 ∨ s=5)) ∨ (r=false ∧ (s=6 ∨ s=7))

instance (l r : Bool) (s : Fin 10) : Decidable (PortExit l r s) :=
  inferInstanceAs (Decidable (_ ∨ _))

theorem local_degree_balance : ∀ l r c s,
    (localNeighbours l r c s).card + (if PortExit l r s then 1 else 0) =
      if LeafSlot l r s then 1 else 3 := by
  decide

def outsideLeft (v : Block m) (s : Fin 10) : Finset (Vertex m) :=
  if h : 0<v.val ∧ (s=4 ∨ s=5) then
    {vertexAt ⟨v.val-1,by have := v.isLt; omega⟩ (if s=4 then 6 else 7)}
  else ∅

def outsideRight (v : Block m) (s : Fin 10) : Finset (Vertex m) :=
  if h : v.val + 1 < m + 2 ∧ (s=6 ∨ s=7) then
    {vertexAt ⟨v.val+1,h.1⟩ (if s=6 then 4 else 5)}
  else ∅

def outside (v : Block m) (s : Fin 10) : Finset (Vertex m) :=
  outsideLeft v s ∪ outsideRight v s

theorem outside_different_block (v : Block m) (s : Fin 10) (u : Vertex m)
    (h : u∈outside v s) : u.1≠v := by
  simp only [outside, Finset.mem_union] at h
  rcases h with h | h
  · by_cases hv : 0 < v.val ∧ (s = 4 ∨ s = 5)
    · simp only [outsideLeft, dif_pos hv, Finset.mem_singleton] at h
      subst u
      intro he
      have hval : v.val - 1 = v.val := congrArg Fin.val he
      omega
    · simp only [outsideLeft, dif_neg hv, Finset.notMem_empty] at h
  · by_cases hv : v.val + 1 < m + 2 ∧ (s = 6 ∨ s = 7)
    · simp only [outsideRight, dif_pos hv, Finset.mem_singleton] at h
      subst u
      intro he
      have hval : v.val + 1 = v.val := congrArg Fin.val he
      omega
    · simp only [outsideRight, dif_neg hv, Finset.notMem_empty] at h

theorem outside_card (v : Block m) (s : Fin 10) :
    (outside v s).card = if PortExit (isLeft v) (isRight v) s then 1 else 0 := by
  have hv := v.isLt
  by_cases hl : v.val=0 <;> by_cases hr : v.val=m+1
  all_goals
    have hp : (0<v.val) ↔ v.val≠0 := by omega
    have hn : (v.val + 1 < m + 2) ↔ v.val≠m+1 := by omega
    fin_cases s <;>
      simp_all [outside, outsideLeft, outsideRight, PortExit, isLeft, isRight, hp, hn]

theorem local_image_mem (c : Block m → Bool) (v : Block m) (s : Fin 10) (u : Vertex m) :
    u∈(localNeighbours (isLeft v) (isRight v) (c v) s).image (vertexAt v) ↔
      v=u.1 ∧ LocalAdj (isLeft v) (isRight v) (c v) s u.2 := by
  rcases u with ⟨w,t⟩
  constructor
  · rintro h
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨rfl,(Finset.mem_filter.mp ha).2⟩
  · rintro ⟨rfl,h⟩
    exact Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩

theorem neighbor_finset (c : Block m → Bool) (v : Block m) (s : Fin 10) :
    (graph c).neighborFinset (vertexAt v s) =
      (localNeighbours (isLeft v) (isRight v) (c v) s).image (vertexAt v) ∪ outside v s := by
  ext u
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_union, local_image_mem]
  rcases u with ⟨w,t⟩
  have hv := v.isLt
  have hw := w.isLt
  by_cases hp : 0<v.val <;> by_cases hn : v.val + 1 < m + 2 <;>
    fin_cases s <;>
    simp [graph, Adj, Connector, vertexAt, outside, outsideLeft, outsideRight,
      hp, hn, Prod.ext_iff, Fin.ext_iff] <;>
    first
    | omega
    | have hleft : w.val + 1 = v.val ↔ w.val = v.val - 1 := by omega
      simp only [hleft]
    | have hright : v.val + 1 = w.val ↔ w.val = v.val + 1 := eq_comm
      simp only [hright]

/-- Degrees of the actual uncoloured graph, not of an abstract gadget model. -/
theorem vertex_degree (c : Block m → Bool) (v : Block m) (s : Fin 10) :
    (graph c).degree (vertexAt v s) = if LeafSlot (isLeft v) (isRight v) s then 1 else 3 := by
  have hd : Disjoint
      ((localNeighbours (isLeft v) (isRight v) (c v) s).image (vertexAt v)) (outside v s) := by
    apply Finset.disjoint_left.mpr
    intro u hu ho
    exact outside_different_block v s u ho ((local_image_mem c v s u).mp hu).1.symm
  unfold SimpleGraph.degree
  rw [neighbor_finset, Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h), outside_card]
  exact local_degree_balance _ _ _ _

theorem degree_by_label (c : Block m → Bool) (u : Vertex m) :
    (graph c).degree u = if IsLabel u then 1 else 3 := by
  rcases u with ⟨v,s⟩
  change (graph c).degree (vertexAt v s) = if IsLabel (vertexAt v s) then 1 else 3
  rw [vertex_degree]
  by_cases h : IsLabel (vertexAt v s)
  · simp [h, (label_iff_slot v s).mp h]
  · have hs : ¬LeafSlot (isLeft v) (isRight v) s := fun hs => h ((label_iff_slot v s).mpr hs)
    simp [h, hs]

theorem labelVertex_injective : Function.Injective (@labelVertex m) := by
  intro x y h
  cases x with
  | inl v =>
      cases y with
      | inl w =>
          have he := congrArg Prod.fst h
          exact congrArg Sum.inl he
      | inr b => cases b <;> have he := congrArg Prod.snd h <;> simp [labelVertex, vertexAt] at he
  | inr b =>
      cases y with
      | inl w => cases b <;> have he := congrArg Prod.snd h <;> simp [labelVertex, vertexAt] at he
      | inr d =>
          cases b <;> cases d <;> simp_all [labelVertex, vertexAt]

theorem label_not_parent (x : Label m) : labelVertex x≠leafParent x := by
  cases x with
  | inl v => simp [labelVertex, leafParent, vertexAt]
  | inr b => cases b <;> simp [labelVertex, leafParent, vertexAt]

theorem parent_not_label (x : Label m) : ¬ IsLabel (leafParent x) := by
  cases x with
  | inl v => simp [leafParent, label_iff_slot, LeafSlot]
  | inr b => cases b <;> simp [leafParent, label_iff_slot, LeafSlot]

theorem labelled_leaf_degree (c : Block m → Bool) (x : Label m) :
    (graph c).degree (labelVertex x)=1 := by
  rw [degree_by_label]
  simp only [if_pos (show IsLabel (labelVertex x) from ⟨x,rfl⟩)]

theorem internal_degree (c : Block m → Bool) (u : Vertex m) (hu : ¬ IsLabel u) :
    (graph c).degree u=3 := by
  simp only [degree_by_label, if_neg hu]

theorem vertex_count (m : ℕ) : Fintype.card (Vertex m)=10*m+20 := by
  simp [Vertex, Block] <;> omega

theorem label_count (m : ℕ) : Fintype.card (Label m)=m+4 := by
  simp [Label, Block] <;> omega

theorem label_finset_card (m : ℕ) : (Finset.univ.filter (@IsLabel m)).card=m+4 := by
  have he : Finset.univ.filter (@IsLabel m) = Finset.univ.image (@labelVertex m) := by
    ext u
    simp [IsLabel]
  rw [he, Finset.card_image_of_injective _ labelVertex_injective, Finset.card_univ, label_count]

theorem degree_sum (c : Block m → Bool) : ∑ u, (graph c).degree u=28*m+52 := by
  have hp : ∀ u : Vertex m,
      (graph c).degree u + 2*(if IsLabel u then 1 else 0)=3 := by
    intro u
    rw [degree_by_label]
    split_ifs <;> rfl
  have hs : (∑ u : Vertex m, ((graph c).degree u +
      2*(if IsLabel u then 1 else 0))) = ∑ _ : Vertex m, 3 :=
    Finset.sum_congr rfl (fun u _ => hp u)
  have hi : ∑ u : Vertex m, (if IsLabel u then 1 else 0)=m+4 := by
    simpa only [Finset.card_eq_sum_ones, Finset.sum_filter] using label_finset_card m
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hi, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, vertex_count] at hs
  omega

theorem edge_count (c : Block m → Bool) : (graph c).edgeFinset.card=14*m+26 := by
  have hs := (graph c).sum_degrees_eq_twice_card_edges
  rw [degree_sum] at hs
  omega

theorem linear_excess (c : Block m → Bool) :
    (graph c).edgeFinset.card - Fintype.card (Vertex m)=4*(m+4)-10 := by
  rw [edge_count, vertex_count]
  omega

end LinearCFI
