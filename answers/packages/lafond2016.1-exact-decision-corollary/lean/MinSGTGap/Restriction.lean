import MinSGTGap.Anchors
import MinSGTGap.Witness

namespace MinSGTGap
variable {A B : Type*} [DecidableEq A] [DecidableEq B]

theorem sameTree_refl (t : Tree A) : SameTree t t := by
  induction t with
  | leaf a => exact .leaf a
  | fork l r ihl ihr => exact .fork ihl ihr

theorem sameTree_map (f : A → B) {t u : Tree A} (h : SameTree t u) :
    SameTree (mapLeaves f t) (mapLeaves f u) := by
  induction h with
  | leaf a => exact .leaf (f a)
  | fork _ _ ihl ihr => exact .fork ihl ihr
  | swap _ _ ihl ihr => exact .swap ihl ihr

theorem localCost_comm (p q : Path) : localCost p q = localCost q p := by
  simp only [localCost,lcp_comm q p,or_comm]
  ring

theorem sameTree_lca_cost (address : A → Path) {t u : Tree A} (h : SameTree t u) :
    lca address t = lca address u ∧ dlCost address t = dlCost address u := by
  induction h with
  | leaf a => exact ⟨rfl,rfl⟩
  | fork _ _ ihl ihr =>
    constructor <;> simp only [lca,dlCost,ihl.1,ihl.2,ihr.1,ihr.2]
  | swap _ _ ihl ihr =>
    constructor
    · simp only [lca,ihl.1,ihr.1,lcp_comm]
    · simp only [dlCost,ihl.1,ihl.2,ihr.1,ihr.2]
      rw [localCost_comm]
      ring

theorem dlCost_fork_swap (address : A → Path) (l r : Tree A) :
    dlCost address (.fork l r) = dlCost address (.fork r l) :=
  (sameTree_lca_cost address (.swap (sameTree_refl l) (sameTree_refl r))).2

theorem subtree_map_inverse (f : A → B) (t : Tree A) {u : Tree B}
    (hu : Subtree u (mapLeaves f t)) : ∃ v, Subtree v t ∧ u = mapLeaves f v := by
  induction t with
  | leaf a => exact ⟨.leaf a,rfl,hu⟩
  | fork l r ihl ihr =>
    rcases hu with hu | hu | hu
    · exact ⟨.fork l r,Or.inl rfl,hu⟩
    · rcases ihl hu with ⟨v,hv,heq⟩
      exact ⟨v,Or.inr (Or.inl hv),heq⟩
    · rcases ihr hu with ⟨v,hv,heq⟩
      exact ⟨v,Or.inr (Or.inr hv),heq⟩

theorem subtree_map (f : A → B) {u t : Tree A} (h : Subtree u t) :
    Subtree (mapLeaves f u) (mapLeaves f t) := by
  induction t with
  | leaf a =>
    have heq : u = .leaf a := h
    subst u
    exact rfl
  | fork l r ihl ihr =>
    rcases h with rfl | h | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (ihl h))
    · exact Or.inr (Or.inr (ihr h))

theorem map_mem_injective (f : A → B) (hf : Function.Injective f) (t : Tree A) (a : A) :
    f a ∈ leaves (mapLeaves f t) ↔ a ∈ leaves t := by
  rw [leaves_map_iff]
  constructor
  · rintro ⟨a',ha',heq⟩
    have he : a' = a := hf heq
    simpa [he] using ha'
  · intro ha; exact ⟨a,ha,rfl⟩

theorem displays_map_iff (f : A → B) (hf : Function.Injective f) (t : Tree A) (a b c : A) :
    Displays (mapLeaves f t) (f a) (f b) (f c) ↔ Displays t a b c := by
  constructor
  · rintro ⟨u,hu,ha,hb,hc⟩
    rcases subtree_map_inverse f t hu with ⟨v,hv,rfl⟩
    exact ⟨v,hv,(map_mem_injective f hf v a).mp ha,(map_mem_injective f hf v b).mp hb,
      fun hc' => hc ((map_mem_injective f hf v c).mpr hc')⟩
  · rintro ⟨u,hu,ha,hb,hc⟩
    exact ⟨mapLeaves f u,subtree_map f hu,(map_mem_injective f hf u a).mpr ha,
      (map_mem_injective f hf u b).mpr hb,fun hc' => hc ((map_mem_injective f hf u c).mp hc')⟩

theorem valid_of_map (f : A → B) (t : Tree A) (h : Valid (mapLeaves f t)) : Valid t := by
  induction t with
  | leaf a => trivial
  | fork l r ihl ihr =>
    refine ⟨ihl h.1,ihr h.2.1,?_⟩
    apply Finset.disjoint_left.mpr
    intro a ha hb
    exact (Finset.disjoint_left.mp h.2.2)
      ((leaves_map_iff f l (f a)).mpr ⟨a,ha,rfl⟩)
      ((leaves_map_iff f r (f a)).mpr ⟨a,hb,rfl⟩)

theorem onlyLeft_exists (u : Tree (Sum A B))
    (h : ∀ b, Sum.inr b ∉ leaves u) : ∃ t : Tree A, u = mapLeaves Sum.inl t := by
  induction u with
  | leaf a =>
    cases a with
    | inl a => exact ⟨.leaf a,rfl⟩
    | inr b => exact False.elim (h b (by simp [leaves]))
  | fork l r ihl ihr =>
    rcases ihl (fun b hb => h b (Finset.mem_union.mpr (Or.inl hb))) with ⟨t,rfl⟩
    rcases ihr (fun b hb => h b (Finset.mem_union.mpr (Or.inr hb))) with ⟨t',rfl⟩
    exact ⟨.fork t t',rfl⟩

theorem onlyRight_exists (u : Tree (Sum A B))
    (h : ∀ a, Sum.inl a ∉ leaves u) : ∃ t : Tree B, u = mapLeaves Sum.inr t := by
  induction u with
  | leaf a =>
    cases a with
    | inr b => exact ⟨.leaf b,rfl⟩
    | inl a => exact False.elim (h a (by simp [leaves]))
  | fork l r ihl ihr =>
    rcases ihl (fun a ha => h a (Finset.mem_union.mpr (Or.inl ha))) with ⟨t,rfl⟩
    rcases ihr (fun a ha => h a (Finset.mem_union.mpr (Or.inr ha))) with ⟨t',rfl⟩
    exact ⟨.fork t t',rfl⟩

theorem prune_left (t : Tree A) :
    prune (@rightProjection A B) (mapLeaves Sum.inl t) = none := by
  induction t with
  | leaf a => rfl
  | fork l r ihl ihr => simp [mapLeaves,prune,ihl,ihr]

theorem prune_right (t : Tree B) :
    prune (@rightProjection A B) (mapLeaves Sum.inr t) = some t := by
  induction t with
  | leaf a => rfl
  | fork l r ihl ihr => simp [mapLeaves,prune,ihl,ihr]

theorem displays_join_left (t : Tree A) (d : Tree B) (a b c : A) :
    Displays (.fork (mapLeaves Sum.inl t) (mapLeaves Sum.inr d)) (Sum.inl a) (Sum.inl b) (Sum.inl c) ↔
      Displays t a b c := by
  constructor
  · rintro ⟨u,hu,ha,hb,hc⟩
    rcases hu with rfl | hu | hu
    · refine ⟨t,subtree_refl t,?_,?_,?_⟩
      · simpa [leaves,leaves_map_iff] using ha
      · simpa [leaves,leaves_map_iff] using hb
      · simpa [leaves,leaves_map_iff] using hc
    · exact (displays_map_iff (Sum.inl : A → A ⊕ B) Sum.inl_injective t a b c).mp ⟨u,hu,ha,hb,hc⟩
    · have hbad := subtree_leaves hu ha
      exfalso
      simpa [leaves_map_iff] using hbad
  · intro h
    rcases (displays_map_iff (Sum.inl : A → A ⊕ B) Sum.inl_injective t a b c).mpr h with ⟨u,hu,ha,hb,hc⟩
    exact ⟨u,Or.inr (Or.inl hu),ha,hb,hc⟩

end MinSGTGap
