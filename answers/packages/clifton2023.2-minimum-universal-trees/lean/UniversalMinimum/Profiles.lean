module

public import UniversalMinimum.Construction

@[expose] public section

namespace UniversalMinimum

theorem displays_iff (s h : Tree) : displays s h = true ↔ Emb s h := by
  induction h generalizing s with
  | leaf =>
    cases s with
    | leaf => simp [displays, displayHost, Emb.leaf]
    | node a b =>
      simp only [displays,displayHost,Bool.false_eq_true,false_iff]
      intro e
      cases e
  | node x y ix iy =>
    cases s with
    | leaf => simp [displays, displayHost, Emb.leaf]
    | node a b =>
      simp only [displays,displayHost,Bool.or_eq_true,Bool.and_eq_true,
        (show ∀ t, displayHost x t = true ↔ Emb t x from ix),
        (show ∀ t, displayHost y t = true ↔ Emb t y from iy),Emb.node_iff]
      tauto

theorem self_mem_targets (s : Tree) : s ∈ finiteTargets s := by
  cases s <;> simp [finiteTargets]

theorem daughters_mem {s a b : Tree} (h : .node a b ∈ finiteTargets s) :
    a ∈ finiteTargets s ∧ b ∈ finiteTargets s := by
  induction s with
  | leaf => simp [finiteTargets] at h
  | node x y ix iy =>
    simp only [finiteTargets,Finset.mem_insert,Finset.mem_union] at h ⊢
    rcases h with h | h | h
    · obtain ⟨rfl,rfl⟩ := Tree.node.inj h
      exact ⟨.inr (.inl (self_mem_targets _)), .inr (.inr (self_mem_targets _))⟩
    · exact ⟨.inr (.inl (ix h).1), .inr (.inl (ix h).2)⟩
    · exact ⟨.inr (.inr (iy h).1), .inr (.inr (iy h).2)⟩

theorem mem_enumerate {n : ℕ} {T : Tree} : T ∈ enumerate n ↔ leaves T=n := by
  induction n using Nat.strong_induction_on generalizing T with
  | ind n ih =>
    rw [enumerate]
    by_cases small : n ≤ 1
    · cases T with
      | leaf =>
        simp only [dite_eq_left small,leaves]
        by_cases z : n = 1 <;> simp [z, eq_comm]
      | node a b =>
        have pa := leaves_pos a; have pb := leaves_pos b
        suffices lim : n < leaves (.node a b) by
          simp only [dite_eq_left small]
          by_cases z : n = 1
          · subst n; simp [lim.ne']
          · simp [z,lim.ne']
        simp only [leaves]; omega
    · simp only [dite_eq_right small,List.mem_flatMap,List.mem_map]
      constructor
      · rintro ⟨k,_,a,am,b,bm,rfl⟩
        have bound := List.mem_range.mp k.property
        rw [leaves,(ih (k.val+1) (by omega)).mp am,(ih (n-(k.val+1)) (by omega)).mp bm]
        omega
      · intro size
        cases T with
        | leaf => simp [leaves] at size; omega
        | node a b =>
          have pa := leaves_pos a; have pb := leaves_pos b
          simp only [leaves] at size
          let k : {k // k ∈ List.range (n-1)} := ⟨leaves a - 1,List.mem_range.mpr (by omega)⟩
          refine ⟨k,by simp,a,(ih _ (by dsimp [k]; omega)).mpr (by dsimp [k]; omega),
            b,(ih _ (by dsimp [k]; omega)).mpr (by dsimp [k]; omega),rfl⟩

theorem demand_in_patterns {n : ℕ} {T : Tree} (h : leaves T=n) : T ∈ patterns n := by
  exact Finset.mem_biUnion.mpr ⟨T,List.mem_toFinset.mpr (mem_enumerate.mpr h),self_mem_targets _⟩

theorem patterns_closed (n : ℕ) : Closed (patterns n) := by
  intro a b h
  obtain ⟨s,hs,h⟩ := Finset.mem_biUnion.mp h
  obtain ⟨ha,hb⟩ := daughters_mem h
  exact ⟨Finset.mem_biUnion.mpr ⟨s,hs,ha⟩,Finset.mem_biUnion.mpr ⟨s,hs,hb⟩⟩

theorem mem_profile {P : Finset Tree} {H s : Tree} :
    s ∈ profile P H ↔ s ∈ P ∧ Emb s H := by
  simp [profile,displays_iff]

/-- At each root, replacing a daughter by a host dominating its profile
preserves every demand and every sub-demand. -/
theorem profile_join (P : Finset Tree) (closed : Closed P) {A B C D : Tree}
    (a : profile P A ⊆ profile P C) (b : profile P B ⊆ profile P D) :
    profile P (.node A B) ⊆ profile P (.node C D) := by
  have posLeft {s : Tree} (h : s∈P) (e : Emb s A) : Emb s C :=
    (mem_profile.mp (a (mem_profile.mpr ⟨h,e⟩))).2
  have posRight {s : Tree} (h : s∈P) (e : Emb s B) : Emb s D :=
    (mem_profile.mp (b (mem_profile.mpr ⟨h,e⟩))).2
  intro s h
  obtain ⟨here,e⟩ := mem_profile.mp h
  apply mem_profile.mpr
  refine ⟨here,?_⟩
  cases s with
  | leaf => exact .leaf _
  | node x y =>
    obtain ⟨hx,hy⟩ := closed here
    rcases Emb.node_iff.mp e with l | r | ⟨u,v⟩ | ⟨u,v⟩
    · exact .left (posLeft here l)
    · exact .right (posRight here r)
    · exact .branch (posLeft hx u) (posRight hy v)
    · exact .flip (posLeft hy u) (posRight hx v)

theorem insert_host_input (P : Finset Tree) (H : Tree) (row : List Tree) {T : Tree}
    (h : T ∈ insertHost P H row) : T=H ∨ T∈row := by
  unfold insertHost at h
  split at h
  · exact .inr h
  · simp only [List.mem_cons,List.mem_filter] at h
    exact h.imp_right And.left

theorem insert_host_dominates (P : Finset Tree) (H : Tree) (row : List Tree) {T : Tree}
    (h : T=H ∨ T∈row) :
    ∃ V ∈ insertHost P H row, profile P T ⊆ profile P V := by
  unfold insertHost
  split
  · rename_i kept
    rcases h with rfl | hm
    · obtain ⟨V,vm,sub⟩ := List.any_eq_true.mp kept
      exact ⟨V,vm,of_decide_eq_true sub⟩
    · exact ⟨T,hm,Finset.Subset.refl _⟩
  · rcases h with rfl | hm
    · exact ⟨T,by simp,Finset.Subset.refl _⟩
    · by_cases sub : profile P T ⊆ profile P H
      · exact ⟨H,by simp,sub⟩
      · exact ⟨T,by simp [hm,sub],Finset.Subset.refl _⟩

theorem prune_subset (P : Finset Tree) (row : List Tree) {T : Tree} (h : T ∈ prune P row) :
    T∈row := by
  induction row with
  | nil => simp [prune] at h
  | cons H hs ih =>
    exact (List.mem_cons).mpr (Or.imp_right ih (insert_host_input P H _ h))

theorem prune_dominates (P : Finset Tree) (row : List Tree) {T : Tree} (h : T∈row) :
    ∃ V ∈ prune P row, profile P T ⊆ profile P V := by
  induction row with
  | nil => simp at h
  | cons H hs ih =>
    rw [prune]
    rcases List.mem_cons.mp h with eq | old
    · exact insert_host_dominates P H _ (.inl eq)
    · obtain ⟨V,vm,sub⟩ := ih old
      obtain ⟨W,wm,sup⟩ := insert_host_dominates P H _ (.inr vm)
      exact ⟨W,wm,sub.trans sup⟩

theorem frontier_size (P : Finset Tree) {n : ℕ} {T : Tree} (h : T∈frontier P n) :
    leaves T=n := by
  induction n using Nat.strong_induction_on generalizing T with
  | ind n ih =>
    rw [frontier] at h
    by_cases small : n ≤ 1
    · by_cases z : n = 1
      · simp [z] at h; simp [h,leaves,z]
      · simp [small,z] at h
    · simp only [dite_eq_right small] at h
      have hm := prune_subset P _ h
      simp only [List.mem_flatMap,List.mem_map] at hm
      obtain ⟨k,_,a,am,b,bm,rfl⟩ := hm
      have bound := List.mem_range.mp k.property
      rw [leaves,ih (k.val+1) (by omega) am,ih (n-(k.val+1)) (by omega) bm]
      omega

theorem frontier_dominates (P : Finset Tree) (closed : Closed P) {H : Tree} :
    ∃ V ∈ frontier P (leaves H), profile P H ⊆ profile P V := by
  induction H with
  | leaf =>
    exact ⟨.leaf,by rw [leaves,frontier]; simp,Finset.Subset.refl _⟩
  | node a b ia ib =>
    obtain ⟨x,xm,ix⟩ := ia
    obtain ⟨y,ym,iy⟩ := ib
    have pa := leaves_pos a; have pb := leaves_pos b
    rw [leaves,frontier]
    simp only [dite_eq_right (by omega : ¬ leaves a+leaves b ≤ 1)]
    let k : {k // k ∈ List.range (leaves a + leaves b - 1)} :=
      ⟨leaves a-1,List.mem_range.mpr (by omega)⟩
    have childA : k.val+1=leaves a := by dsimp [k]; omega
    have childB : leaves a+leaves b-(k.val+1)=leaves b := by omega
    let row := (List.range (leaves a+leaves b-1)).attach.flatMap fun j =>
      (frontier P (j.val+1)).flatMap fun s =>
        (frontier P (leaves a+leaves b-(j.val+1))).map fun t => Tree.node s t
    have inrow : .node x y ∈ row := by
      simp only [row,List.mem_flatMap,List.mem_map]
      exact ⟨k,by simp,x,childA.symm ▸ xm,y,childB.symm ▸ ym,rfl⟩
    obtain ⟨V,vm,sub⟩ := prune_dominates P row inrow
    exact ⟨V,vm,(profile_join P closed ix iy).trans sub⟩

theorem complete_iff (n : ℕ) (H : Tree) : complete n H = true ↔ Universal n H := by
  simp only [complete,List.all_eq_true,Universal,mem_enumerate,displays_iff]

theorem succeeds_iff (n m : ℕ) : succeeds n m = true ↔ ∃ H, leaves H=m ∧ Universal n H := by
  constructor
  · intro h
    obtain ⟨H,hm,c⟩ := List.any_eq_true.mp h
    exact ⟨H,frontier_size _ hm,(complete_iff ..).mp c⟩
  · rintro ⟨H,rfl,u⟩
    obtain ⟨V,vm,dom⟩ := frontier_dominates (patterns n) (patterns_closed n) (H:=H)
    apply List.any_eq_true.mpr
    exact ⟨V,vm,(complete_iff ..).mpr fun T ht =>
      (mem_profile.mp (dom (mem_profile.mpr ⟨demand_in_patterns ht,u T ht⟩))).2⟩

end UniversalMinimum
