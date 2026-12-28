module
public import PendantKernel.GraftScore
public import PendantKernel.Optimum
@[expose] public section
namespace PendantKernel

def optionLeaves : Option Tree → List Nat
  | none => []
  | some T => leaves T

theorem optionLeaves_merge (A B : Option Tree) :
    optionLeaves (mergeTree A B) = optionLeaves A ++ optionLeaves B := by
  cases A <;> cases B <;> simp [mergeTree,optionLeaves,leaves]

theorem optionLeaves_restrict (keep : Nat → Bool) (T : Tree) :
    optionLeaves (restrict keep T) = (leaves T).filter keep := by
  induction T with
  | tip x => cases h : keep x <;> simp [restrict,optionLeaves,leaves,h]
  | fork A B hA hB => simp [restrict,optionLeaves_merge,hA,hB,leaves,List.filter_append]

theorem restrict_valid (V W : Finset Nat) (T : Tree) (validT : valid V T)
    (sub : W ⊆ V) (hne : W.Nonempty) :
    ∃ R, restrict (fun x => decide (x ∈ W)) T = some R ∧ valid W R := by
  classical
  have leavesEq : optionLabs (restrict (fun x => decide (x ∈ W)) T) = W := by
    rw [restrict_leaves,validT.2]
    ext x
    simp only [Finset.mem_filter,decide_eq_true_iff]
    exact ⟨fun h => h.2,fun h => ⟨sub h,h⟩⟩
  cases hr : restrict (fun x => decide (x ∈ W)) T with
  | none =>
    rw [hr] at leavesEq
    exact (hne.ne_empty leavesEq.symm).elim
  | some R =>
    refine ⟨R,rfl,?_,?_⟩
    · have hl := optionLeaves_restrict (fun x => decide (x ∈ W)) T
      rw [hr] at hl
      change leaves R = _ at hl
      rw [hl]
      exact validT.1.filter _
    · simpa only [hr,optionLabs] using leavesEq

def relabel (f : Nat → Nat) : Tree → Tree
  | .tip x => .tip (f x)
  | .fork A B => .fork (relabel f A) (relabel f B)

theorem leaves_relabel (f : Nat → Nat) (T : Tree) : leaves (relabel f T) = (leaves T).map f := by
  induction T with
  | tip x => rfl
  | fork A B hA hB => simp [relabel,leaves,hA,hB]

theorem clades_relabel (f : Nat → Nat) (T : Tree) :
    clades (relabel f T) = (clades T).map (fun C => C.image f) := by
  induction T with
  | tip x => simp [relabel,clades]
  | fork A B hA hB => simp [relabel,clades,leaves,leaves_relabel,hA,hB,List.toFinset_map,Finset.image_union]

theorem relabel_valid (V : Finset Nat) (T : Tree) (good : valid V T) (f : Nat → Nat)
    (inj : Set.InjOn f V) : valid (V.image f) (relabel f T) := by
  constructor
  · rw [leaves_relabel]
    apply List.Nodup.map_on _ good.1
    intro a ha b hb hab
    apply inj _ _ hab
    · have hh : a ∈ (leaves T).toFinset := by simpa using ha
      rwa [good.2] at hh
    · have hh : b ∈ (leaves T).toFinset := by simpa using hb
      rwa [good.2] at hh
  · simp only [leaves_relabel,List.toFinset_map,good.2]

theorem image_inter_in (W A B : Finset Nat) (f : Nat → Nat) (inj : Set.InjOn f W)
    (hA : A ⊆ W) (hB : B ⊆ W) : (A.image f) ∩ (B.image f) = (A ∩ B).image f := by
  ext y
  constructor
  · intro hy
    obtain ⟨haImage,hbImage⟩ := Finset.mem_inter.mp hy
    obtain ⟨a,haA,haY⟩ := Finset.mem_image.mp haImage
    obtain ⟨b,hbB,hbY⟩ := Finset.mem_image.mp hbImage
    have ab : a = b := inj (hA haA) (hB hbB) (haY.trans hbY.symm)
    subst b
    exact Finset.mem_image.mpr ⟨a,Finset.mem_inter.mpr ⟨haA,hbB⟩,haY⟩
  · intro hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_inter.mp hx).1,
      Finset.mem_image_of_mem f (Finset.mem_inter.mp hx).2⟩

theorem image_injective_in (W A B : Finset Nat) (f : Nat → Nat) (inj : Set.InjOn f W)
    (hA : A ⊆ W) (hB : B ⊆ W) (heq : A.image f = B.image f) : A = B := by
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,hfy⟩ := Finset.mem_image.mp (heq ▸ Finset.mem_image_of_mem f hx)
    have xy := inj (hA hx) (hB hy) hfy.symm
    simpa only [xy] using hy
  · intro hx
    obtain ⟨y,hy,hfy⟩ := Finset.mem_image.mp (heq.symm ▸ Finset.mem_image_of_mem f hx)
    have xy := inj (hB hx) (hA hy) hfy.symm
    simpa only [xy] using hy

theorem image_diff_in (W A B : Finset Nat) (f : Nat → Nat) (inj : Set.InjOn f W)
    (hA : A ⊆ W) (hB : B ⊆ W) : (A\B).image f = A.image f \ B.image f := by
  ext y
  constructor
  · intro hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_sdiff.mp hx).1,?_⟩
    intro hf
    obtain ⟨z,hz,hzx⟩ := Finset.mem_image.mp hf
    have zx := inj (hB hz) (hA (Finset.mem_sdiff.mp hx).1) hzx
    subst z
    exact (Finset.mem_sdiff.mp hx).2 hz
  · intro hy
    obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_image_of_mem f (Finset.mem_sdiff.mpr
      ⟨hx,fun h => hb (Finset.mem_image_of_mem f h)⟩)

theorem apart_relabel (W : Finset Nat) (T : Tree) (f : Nat → Nat) (inj : Set.InjOn f W)
    (leafSub : (leaves T).toFinset ⊆ W) (q s : Finset Nat) (qsub : q ⊆ W) (ssub : s ⊆ q) :
    apart (relabel f T) (q.image f) (s.image f) = apart T q s := by
  have sim := image_diff_in W q s f inj qsub (ssub.trans qsub)
  apply Bool.eq_iff_iff.mpr
  rw [apart_iff,apart_iff,clades_relabel]
  constructor
  · rintro ⟨D,hD,hside⟩
    obtain ⟨C,hC,rfl⟩ := List.mem_map.mp hD
    have int := image_inter_in W q C f inj qsub ((clades_subset T C hC).trans leafSub)
    rw [int] at hside
    refine ⟨C,hC,?_⟩
    rcases hside with heq | heq
    · exact Or.inl (image_injective_in W _ s f inj (Finset.inter_subset_left.trans qsub) (ssub.trans qsub) heq)
    · right
      rw [← sim] at heq
      exact image_injective_in W _ _ f inj (Finset.inter_subset_left.trans qsub)
        (Finset.sdiff_subset.trans qsub) heq
  · rintro ⟨C,hC,hside⟩
    refine ⟨C.image f,List.mem_map.mpr ⟨C,hC,rfl⟩,?_⟩
    rw [image_inter_in W q C f inj qsub ((clades_subset T C hC).trans leafSub)]
    rcases hside with heq | heq
    · left; rw [heq]
    · right; rw [heq,sim]

end PendantKernel
