import WeightedSmall.Derandomize

namespace WeightedSmall
open scoped BigOperators

theorem base_budget {α : Type*} [Fintype α] [DecidableEq α]
    (k : ℕ) (f : α → ℕ) : (baseClusters k f).card ≤ k+(k-1) := by
  unfold baseClusters
  calc
    _ ≤ ((Finset.range k).image (bucket f)).card +
        ((Finset.range (k-1)).image (suffix f)).card := Finset.card_union_le _ _
    _ ≤ (Finset.range k).card+(Finset.range (k-1)).card :=
      Nat.add_le_add (Finset.card_image_le) (Finset.card_image_le)
    _ = _ := by simp

theorem bucket_laminar {α : Type*} [Fintype α]
    (f : α → ℕ) (i j : ℕ) :
    bucket f i ⊆ bucket f j ∨ bucket f j ⊆ bucket f i ∨
      Disjoint (bucket f i) (bucket f j) := by
  by_cases h : i=j
  · subst j; exact Or.inl (Finset.Subset.refl _)
  · right; right
    apply Finset.disjoint_left.mpr
    intro x hx hy
    simp only [bucket,Finset.mem_filter,Finset.mem_univ,true_and] at hx hy
    exact h (hx.symm.trans hy)

theorem bucket_suffix_laminar {α : Type*} [Fintype α]
    (f : α → ℕ) (i j : ℕ) :
    bucket f i ⊆ suffix f j ∨ Disjoint (bucket f i) (suffix f j) := by
  by_cases h : j ≤ i
  · left
    intro x hx
    have heq : f x=i := by simpa [bucket] using hx
    simpa [suffix,heq] using h
  · right
    apply Finset.disjoint_left.mpr
    intro x hx hy
    simp only [bucket,suffix,Finset.mem_filter,Finset.mem_univ,true_and] at hx hy
    exact h (hx ▸ hy)

theorem suffix_laminar {α : Type*} [Fintype α]
    (f : α → ℕ) (i j : ℕ) :
    suffix f i ⊆ suffix f j ∨ suffix f j ⊆ suffix f i := by
  rcases le_total i j with h | h
  · right; intro x hx
    simp only [suffix,Finset.mem_filter,Finset.mem_univ,true_and] at hx ⊢
    exact h.trans hx
  · left; intro x hx
    simp only [suffix,Finset.mem_filter,Finset.mem_univ,true_and] at hx ⊢
    exact h.trans hx

theorem base_laminar {α : Type*} [Fintype α] [DecidableEq α]
    (k : ℕ) (f : α → ℕ) : Laminar (baseClusters k f) := by
  intro A hA B hB
  simp only [baseClusters,Finset.mem_union,Finset.mem_image] at hA hB
  rcases hA with ⟨i,_,rfl⟩ | ⟨i,_,rfl⟩ <;>
    rcases hB with ⟨j,_,rfl⟩ | ⟨j,_,rfl⟩
  · exact bucket_laminar f i j
  · rcases bucket_suffix_laminar f i j with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · rcases bucket_suffix_laminar f j i with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h.symm)
  · rcases suffix_laminar f i j with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

theorem base_display_iff {α : Type*} [Fintype α] [DecidableEq α]
    (k : ℕ) (f : α → ℕ) (hf : ∀ x,f x<k) (r : Triplet α) :
    clusterDisplays (baseClusters k f) r ↔
      baseDisplays (f r.left) (f r.right) (f r.out) := by
  constructor
  · rintro ⟨C,hC,hl,hr,ho⟩
    simp only [baseClusters,Finset.mem_union,Finset.mem_image] at hC
    rcases hC with ⟨i,_,rfl⟩ | ⟨i,_,rfl⟩
    · simp only [bucket,Finset.mem_filter,Finset.mem_univ,true_and] at hl hr ho
      exact Or.inl ⟨hl.trans hr.symm,by omega⟩
    · simp only [suffix,Finset.mem_filter,Finset.mem_univ,true_and] at hl hr ho
      unfold baseDisplays
      by_cases h : f r.left=f r.right
      · exact Or.inl ⟨h,by omega⟩
      · exact Or.inr ⟨h,by omega,by omega⟩
  · rintro (⟨heq,hne⟩ | ⟨hne,hl,hr⟩)
    · refine ⟨bucket f (f r.left),?_,?_,?_,?_⟩
      · apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨f r.left,Finset.mem_range.mpr (hf _),rfl⟩
      · simp [bucket]
      · simp [bucket,heq]
      · simp [bucket,hne.symm]
    · refine ⟨suffix f (f r.out+1),?_,?_,?_,?_⟩
      · apply Finset.mem_union_right
        apply Finset.mem_image.mpr
        refine ⟨f r.out+1,Finset.mem_range.mpr ?_,rfl⟩
        have hfl := hf r.left
        have hfr := hf r.right
        omega
      · simp [suffix]; omega
      · simp [suffix]; omega
      · simp [suffix]

theorem base_full {α : Type*} [Fintype α] [DecidableEq α]
    (k : ℕ) (hk : 0<k) (f : α → ℕ) (hf : ∀ x,f x<k) :
    Finset.univ ∈ baseClusters k f := by
  by_cases h1 : k=1
  · have hb : bucket f 0=Finset.univ := by
      ext x
      have hx := hf x
      simp only [bucket,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
      omega
    rw [← hb]
    apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨0,by simp [h1],rfl⟩
  · have hs : suffix f 0=Finset.univ := by ext x; simp [suffix]
    rw [← hs]
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨0,by simp; omega,rfl⟩

theorem even_budget {α : Type*} [Fintype α] [DecidableEq α]
    {h : ℕ} (f : α → EvenSlot h) : (evenClusters f).card ≤ 2*h+2 := by
  have hb := base_budget (h+1) (macroIndex ∘ f)
  unfold evenClusters
  have hi := Finset.card_insert_le (Finset.univ.filter
    (fun x => f x=Sum.inr true)) (baseClusters (h+1) (macroIndex ∘ f))
  omega

theorem even_laminar {α : Type*} [Fintype α] [DecidableEq α]
    {h : ℕ} (f : α → EvenSlot h) : Laminar (evenClusters f) := by
  let C := Finset.univ.filter (fun x => f x=Sum.inr true)
  have core := base_laminar (h+1) (macroIndex ∘ f)
  have hc (A) (hA : A ∈ baseClusters (h+1) (macroIndex ∘ f)) :
      C ⊆ A ∨ Disjoint C A := by
    simp only [baseClusters,Finset.mem_union,Finset.mem_image] at hA
    rcases hA with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
    · by_cases heq : i=h
      · left
        intro x hx
        simp only [C,Finset.mem_filter,Finset.mem_univ,true_and] at hx
        simp [bucket,Function.comp_apply,hx,macroIndex,heq]
      · right
        apply Finset.disjoint_left.mpr
        intro x hx hy
        simp only [C,Finset.mem_filter,Finset.mem_univ,true_and] at hx
        change x ∈ Finset.univ.filter (fun z => macroIndex (f z) = i) at hy
        have he := (Finset.mem_filter.mp hy).2
        rw [hx] at he
        exact heq he.symm
    · left
      intro x hx
      have hi' : i<h := by simpa using hi
      simp only [C,Finset.mem_filter,Finset.mem_univ,true_and] at hx
      change x ∈ Finset.univ.filter (fun z => i ≤ macroIndex (f z))
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hx]; exact hi'.le⟩
  intro A hA B hB
  change A ∈ insert C _ at hA
  change B ∈ insert C _ at hB
  rcases Finset.mem_insert.mp hA with rfl | hA <;>
    rcases Finset.mem_insert.mp hB with rfl | hB
  · exact Or.inl (Finset.Subset.refl _)
  · rcases hc B hB with hh | hh
    · exact Or.inl hh
    · exact Or.inr (Or.inr hh)
  · rcases hc A hA with hh | hh
    · exact Or.inr (Or.inl hh)
    · exact Or.inr (Or.inr hh.symm)
  · exact core A hA B hB

theorem macro_lt {h : ℕ} (s : EvenSlot h) : macroIndex s<h+1 := by
  rcases s with i | b
  · exact i.isLt.trans (Nat.lt_succ_self _)
  · simp [macroIndex]

theorem even_display_iff {α : Type*} [Fintype α] [DecidableEq α]
    {h : ℕ} (f : α → EvenSlot h) (r : Triplet α) :
    clusterDisplays (evenClusters f) r ↔
      evenKernel (f r.left) (f r.right) (f r.out)=1 := by
  classical
  have hb := base_display_iff (h+1) (macroIndex ∘ f) (fun x => macro_lt (f x)) r
  have hset : clusterDisplays (evenClusters f) r ↔
      clusterDisplays (baseClusters (h+1) (macroIndex ∘ f)) r ∨
      (f r.left=Sum.inr true ∧ f r.right=Sum.inr true ∧ f r.out≠Sum.inr true) := by
    simp only [clusterDisplays,evenClusters,Finset.mem_insert]
    constructor
    · rintro ⟨C,hC,hl,hr,ho⟩
      rcases hC with rfl | hC
      · right; simpa using And.intro hl (And.intro hr ho)
      · exact Or.inl ⟨C,hC,hl,hr,ho⟩
    · rintro (⟨C,hC,hl,hr,ho⟩ | ⟨hl,hr,ho⟩)
      · exact ⟨C,Or.inr hC,hl,hr,ho⟩
      · exact ⟨_,Or.inl rfl,by simpa using hl,by simpa using hr,by simpa using ho⟩
  rw [hset,hb]
  rcases hL : f r.left with i | a <;>
    rcases hR : f r.right with j | b <;>
    rcases hO : f r.out with k | c
  all_goals simp only [Function.comp_apply,hL,hR,hO,macroIndex,evenKernel,baseKernel]
  all_goals try { cases a }
  all_goals try { cases b }
  all_goals try { cases c }
  all_goals simp only [macroIndex,Sum.inl_ne_inr,Sum.inr_ne_inl,Sum.inr.injEq,
    reduceCtorEq,not_false_eq_true,and_true,true_and,
    and_false,false_and,if_true,if_false,zero_add,add_zero]
  all_goals try have hi := i.isLt
  all_goals try have hj := j.isLt
  all_goals try have hk := k.isLt
  all_goals unfold baseDisplays
  all_goals split_ifs <;> simp_all <;> try omega
  have display_eq_one (p : Prop) [Decidable p] : p ↔ (if p then (1 : ℝ) else 0) = 1 := by
    by_cases hp : p <;> simp [hp]
  exact display_eq_one (baseDisplays (macroIndex (Sum.inl i : EvenSlot h))
    (macroIndex (Sum.inl j : EvenSlot h)) (macroIndex (Sum.inr c : EvenSlot h)))

theorem even_kernel_binary {h : ℕ} (a b c : EvenSlot h) :
    evenKernel a b c=0 ∨ evenKernel a b c=1 := by
  by_cases hb : a=Sum.inr true ∧ b=Sum.inr true ∧ c=Sum.inr false
  · rcases hb with ⟨rfl,rfl,rfl⟩
    right
    simp [evenKernel,baseKernel,baseDisplays,macroIndex]
  · simp only [evenKernel,if_neg hb,add_zero]
    unfold baseKernel
    split_ifs <;> simp

theorem even_hierarchy_guarantee {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] (h : ℕ) (rows : ι → Triplet α) (w : ι → ℝ) :
    ∃ H : Finset (Finset α), Finset.univ ∈ H ∧ Laminar H ∧ H.card ≤ 2*h+2 ∧
      evenRatio h*(∑ i,w i) ≤ clusterScore H rows w := by
  classical
  obtain ⟨f,hf⟩ := even_weighted_guarantee h rows w
  have hfull : Finset.univ ∈ evenClusters f := by
    exact Finset.mem_insert_of_mem (base_full (h+1) (by omega) (macroIndex ∘ f)
      (fun x => macro_lt (f x)))
  refine ⟨evenClusters f,hfull,even_laminar f,even_budget f,?_⟩
  convert hf using 1
  unfold clusterScore score
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  have hiff := even_display_iff f (rows i)
  rcases even_kernel_binary (f (rows i).left) (f (rows i).right)
      (f (rows i).out) with hzero | hone
  · have hnot : ¬clusterDisplays (evenClusters f) (rows i) := by
      intro hh
      have := hiff.mp hh
      linarith
    simp [hnot,hzero]
  · have hyes := hiff.mpr hone
    simp [hyes,hone]

theorem odd_hierarchy_guarantee {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] (k : ℕ) (hk : 0<k) (rows : ι → Triplet α) (w : ι → ℝ) :
    ∃ H : Finset (Finset α), Finset.univ ∈ H ∧ Laminar H ∧ H.card ≤ 2*k-1 ∧
      oddRatio k*(∑ i,w i) ≤ clusterScore H rows w := by
  classical
  obtain ⟨f,hf⟩ := odd_weighted_guarantee k hk rows w
  let g := fun x => (f x).val
  have hg : ∀ x,g x<k := fun x => (f x).isLt
  refine ⟨baseClusters k g,base_full k hk g hg,base_laminar k g,?_,?_⟩
  · have hb := base_budget k g
    omega
  · convert hf using 1
    unfold clusterScore score
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    rw [base_display_iff k g hg]
    dsimp only [g]
    unfold baseKernel
    split_ifs <;> rfl

end WeightedSmall
