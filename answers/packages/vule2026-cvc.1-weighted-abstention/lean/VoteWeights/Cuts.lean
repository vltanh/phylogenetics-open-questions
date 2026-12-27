module

public import VoteWeights.NetDefs

public noncomputable section

namespace VoteWeights

open Finset
open scoped Classical

theorem mem_block {m : ℕ} {i : Fin 2} {x : Vert m} :
    x ∈ block m i ↔ x.1 = i := by
  simp [block]

theorem card_block (m : ℕ) (i : Fin 2) : (block m i).card = m := by
  have h : block m i = (univ : Finset (Fin m)).image (fun j => (i, j)) := by
    ext ⟨b, j⟩
    simp [mem_block, eq_comm]
  rw [h, card_image_of_injective _ (by intro a b h; exact congrArg Prod.snd h)]
  simp

theorem sdiff_block_zero (m : ℕ) :
    univ \ block m 0 = block m 1 := by
  ext ⟨i, x⟩
  fin_cases i <;> simp [mem_block]

theorem pool_no_swap {m r : ℕ} {f : Fin m → Option (Fin r)} {e : Link m}
    (he : e ∈ pool f) : e.swap ∉ pool f := by
  intro hs
  have h := (mem_filter.mp he).2.1
  have h' := (mem_filter.mp hs).2.1
  simp only [Prod.fst_swap, Prod.snd_swap] at h'
  omega

theorem pool_or_swap {m r : ℕ} (f : Fin m → Option (Fin r)) {x y : Vert m}
    (h : x ≠ y) : (x,y) ∈ pool f ∨ (y,x) ∈ pool f ↔ permitted f x y := by
  have hs : permitted f y x ↔ permitted f x y := by
    unfold permitted
    rw [eq_comm (a := y.1), eq_comm (a := f y.2) (b := f x.2)]
    tauto
  simp only [pool, mem_filter, mem_univ, true_and, hs]
  rw [← or_and_right]
  refine and_iff_right ?_
  have hne : x.1 ≠ y.1 ∨ x.2 ≠ y.2 := by
    by_contra! heq
    exact h (Prod.ext heq.1 heq.2)
  omega

/-- Each graph edge is stored in a single orientation. The cut sum uses the
orientation with its first endpoint on the chosen side. -/
theorem cutWeight_eq_card {m r : ℕ} {f : Fin m → Option (Fin r)} {G : Finset (Link m)}
    (hG : G ⊆ pool f) (S A : Finset (Vert m)) :
    cutWeight G S A = (G ∩ cutPool f S A).card := by
  have hc : cutWeight G S A =
      ((A ×ˢ (S \ A)).filter fun e => e ∈ G ∨ e.swap ∈ G).card := by
    rw [card_filter, sum_product]
    rfl
  rw [hc, eq_comm]
  refine card_bij (fun e _ => if e.1 ∈ A then e else e.swap) ?_ ?_ ?_
  · intro e he
    obtain ⟨hg, hp⟩ := mem_inter.mp he
    rcases (mem_filter.mp hp).2 with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · rw [ite_eq_left hu]
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hu, hv⟩, .inl hg⟩
    · rw [ite_eq_right (mem_sdiff.mp hu).2]
      refine mem_filter.mpr ⟨mem_product.mpr ⟨hv, hu⟩, .inr ?_⟩
      simpa using hg
  · intro e he d hd hed
    have oe := pool_no_swap (hG (mem_inter.mp he).1)
    have od := pool_no_swap (hG (mem_inter.mp hd).1)
    split_ifs at hed with hu hv hv
    · exact hed
    · exact False.elim (od (hed ▸ hG (mem_inter.mp he).1))
    · exact False.elim (oe (hed.symm ▸ hG (mem_inter.mp hd).1))
    · simpa using hed
  · intro e he
    obtain ⟨hm, hg⟩ := mem_filter.mp he
    obtain ⟨hu, hv⟩ := mem_product.mp hm
    rcases hg with hg | hg
    · exact ⟨e, mem_inter.mpr ⟨hg, mem_filter.mpr ⟨hG hg, .inl ⟨hu, hv⟩⟩⟩, ite_eq_left hu⟩
    · refine ⟨e.swap, mem_inter.mpr ⟨hg, mem_filter.mpr ⟨hG hg, .inr ⟨hu, hv⟩⟩⟩, ?_⟩
      rw [Prod.fst_swap, ite_eq_right (mem_sdiff.mp hv).2, Prod.swap_swap]

theorem card_cutPool_eq_sum {m r : ℕ} (f : Fin m → Option (Fin r)) (S A : Finset (Vert m)) :
    (cutPool f S A).card = ∑ x ∈ A, ((S \ A).filter (fun y => permitted f x y)).card := by
  have h : pool f ∩ cutPool f S A = cutPool f S A :=
    inter_eq_right.mpr (filter_subset _ _)
  rw [← h, ← cutWeight_eq_card (G := pool f) (Subset.refl _)]
  apply sum_congr rfl
  intro x hx
  rw [card_filter]
  apply sum_congr rfl
  intro y hy
  have hxy : x ≠ y := fun heq => (mem_sdiff.mp hy).2 (heq ▸ hx)
  simp only [pool_or_swap f hxy]

theorem card_cutPool_inter_le_one {m r : ℕ} (f : Fin m → Option (Fin r)) (S : Finset (Vert m))
    {x y : Vert m} (hne : x ≠ y) :
    (cutPool f S {x} ∩ cutPool f S {y}).card ≤ 1 := by
  have h : ∀ e ∈ cutPool f S {x} ∩ cutPool f S {y},
      e ∈ pool f ∧ (e = (x,y) ∨ e = (y,x)) := by
    rintro ⟨u, v⟩ he
    obtain ⟨ha, hb⟩ := mem_inter.mp he
    refine ⟨(mem_filter.mp ha).1, ?_⟩
    have hx := (mem_filter.mp ha).2
    have hy := (mem_filter.mp hb).2
    simp only [crosses, mem_singleton] at hx hy
    rcases hx with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      rcases hy with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp_all
  rw [card_le_one]
  intro e he d hd
  obtain ⟨hp, rfl | rfl⟩ := h e he <;>
    obtain ⟨hq, rfl | rfl⟩ := h d hd <;>
    first | rfl | exact False.elim (pool_no_swap hp hq)

theorem mem_cutPool_cross {m r : ℕ} {f : Fin m → Option (Fin r)} {e : Link m} :
    e ∈ cutPool f univ (block m 0) ↔
      e.1.1 = 0 ∧ e.2.1 = 1 ∧ permitted f e.1 e.2 := by
  simp only [cutPool, pool, mem_filter, mem_univ, true_and, crosses,
    sdiff_block_zero, mem_block]
  constructor
  · rintro ⟨⟨ho, hp⟩, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
    · exact ⟨ha, hb, hp⟩
    · omega
  · rintro ⟨ha, hb, hp⟩
    exact ⟨⟨.inl (by omega), hp⟩, .inl ⟨ha,hb⟩⟩

theorem card_cutPool_cross {m r : ℕ} (f : Fin m → Option (Fin r)) :
    (cutPool f univ (block m 0)).card = crossPotential f := by
  unfold crossPotential
  refine card_bij' (fun e _ => (e.1.2, e.2.2)) (fun e _ => ((0,e.1), (1,e.2))) ?_ ?_ ?_ ?_
  · rintro ⟨⟨i,x⟩,⟨j,y⟩⟩ he
    obtain ⟨hi,hj,h⟩ := mem_cutPool_cross.mp he
    simp only at hi hj
    subst i j
    exact mem_filter.mpr ⟨mem_univ _, h⟩
  · intro e he
    exact mem_cutPool_cross.mpr ⟨rfl,rfl,(mem_filter.mp he).2⟩
  · intro e he
    obtain ⟨hi,hj,_⟩ := mem_cutPool_cross.mp he
    exact Prod.ext (Prod.ext hi.symm rfl) (Prod.ext hj.symm rfl)
  · intro e _
    rfl

theorem edgeProb_cross {m r : ℕ} {f : Fin m → Option (Fin r)} {e : Link m}
    (a b : ℝ) (he : e ∈ cutPool f univ (block m 0)) :
    edgeProb m a b e = b * Real.log (m : ℝ) / (m : ℝ)^2 := by
  obtain ⟨hi,hj,_⟩ := mem_cutPool_cross.mp he
  simp [edgeProb, hi, hj]

theorem edgeProb_internal {m r : ℕ} {f : Fin m → Option (Fin r)}
    {i : Fin 2} {A : Finset (Vert m)} {e : Link m}
    (a b : ℝ) (hA : A ⊆ block m i) (he : e ∈ cutPool f (block m i) A) :
    edgeProb m a b e = a * Real.log (m : ℝ) / m := by
  have heq : e.1.1 = e.2.1 := by
    rcases (mem_filter.mp he).2 with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact (mem_block.mp (hA h)).trans (mem_block.mp (mem_sdiff.mp h').1).symm
    · exact (mem_block.mp (mem_sdiff.mp h').1).trans (mem_block.mp (hA h)).symm
  exact ite_eq_left heq

/-- Restricting a cut to a subset of vertices retains only edges of the original cut. -/
theorem cutWeight_restrict {X : Type*} [DecidableEq X] (G : Finset (X × X)) {S T : Finset X}
    (h : T ⊆ S) (A : Finset X) :
    cutWeight G T (A ∩ T) ≤ cutWeight G S A := by
  have hd : T \ (A ∩ T) ⊆ S \ A := by
    intro x hx
    obtain ⟨hx, hx'⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨h hx, fun ha => hx' (mem_inter.mpr ⟨ha, hx⟩)⟩
  unfold cutWeight
  refine le_trans ?_ (sum_le_sum_of_subset (inter_subset_left (s₁ := A) (s₂ := T)))
  exact sum_le_sum (fun _ _ => sum_le_sum_of_subset hd)

theorem cutWeight_complement {X : Type*} [DecidableEq X] (G : Finset (X × X))
    {S A : Finset X} (ha : A ⊆ S) :
    cutWeight G S (S \ A) = cutWeight G S A := by
  unfold cutWeight
  rw [Finset.sdiff_sdiff_eq_self ha, sum_comm]
  simp only [or_comm]

/-- Every output part passes the stopping test on its own induced subgraph. -/
theorem WCC.member {X : Type*} [DecidableEq X] {G : Finset (X × X)} {k : ℕ → ℝ}
    {S T : Finset X} {P : Finset (Finset X)} (h : WCC G k S P) (ht : T ∈ P) :
    T ⊆ S ∧ ∀ A, eligibleSide T A → k T.card < (cutWeight G T A : ℝ) := by
  induction h with
  | stop S stop =>
    obtain rfl := mem_singleton.mp ht
    exact ⟨Subset.refl _, stop⟩
  | split S A L R side _ _ _ _ ihL ihR =>
    rcases mem_union.mp ht with hl | hr
    · obtain ⟨ht, stop⟩ := ihL hl
      exact ⟨ht.trans side.2.1, stop⟩
    · obtain ⟨ht, stop⟩ := ihR hr
      exact ⟨ht.trans sdiff_subset, stop⟩

/-- A nontrivial output refines the first qualifying cut. -/
theorem WCC.first_cut {X : Type*} [DecidableEq X] {G : Finset (X × X)} {k : ℕ → ℝ}
    {S : Finset X} {P : Finset (Finset X)} (h : WCC G k S P) (hp : P ≠ {S}) :
    ∃ A, eligibleSide S A ∧ (cutWeight G S A : ℝ) ≤ k S.card ∧
      ∀ T ∈ P, T ⊆ A ∨ T ⊆ S \ A := by
  cases h with
  | stop => exact (hp rfl).elim
  | split S A L R side cheap _ hl hr =>
    refine ⟨A, side, cheap, ?_⟩
    intro T ht
    rcases mem_union.mp ht with ht | ht
    · exact .inl (hl.member ht).1
    · exact .inr (hr.member ht).1

theorem side_is_block {m : ℕ} {A : Finset (Vert m)} (ha : eligibleSide univ A)
    (hall : ∀ i, block m i ⊆ A ∨ block m i ⊆ univ \ A) :
    A = block m 0 ∨ A = block m 1 := by
  have hcov : ∀ x : Vert m, x ∈ block m 0 ∨ x ∈ block m 1 := by
    rintro ⟨i, j⟩
    fin_cases i <;> simp [mem_block]
  rcases hall 0 with h0 | h0 <;> rcases hall 1 with h1 | h1
  · exact (ha.2.2 (fun ⦃x⦄ _ => (hcov x).elim (@h0 x) (@h1 x))).elim
  · left
    refine Subset.antisymm ?_ h0
    intro x hx
    exact (hcov x).resolve_right (fun h => (mem_sdiff.mp (h1 h)).2 hx)
  · right
    refine Subset.antisymm ?_ h1
    intro x hx
    exact (hcov x).resolve_left (fun h => (mem_sdiff.mp (h0 h)).2 hx)
  · obtain ⟨x,hx⟩ := ha.1
    exact ((mem_sdiff.mp ((hcov x).elim (@h0 x) (@h1 x))).2 hx).elim

theorem cutWeight_at_block {m : ℕ} (G : Finset (Link m)) {A : Finset (Vert m)}
    (ha : A = block m 0 ∨ A = block m 1) :
    cutWeight G univ A = cutWeight G univ (block m 0) := by
  rcases ha with rfl | rfl
  · rfl
  · rw [← sdiff_block_zero m, cutWeight_complement G (subset_univ _)]

theorem wcc_cross_le {m : ℕ} {G : Finset (Link m)} {k : ℕ → ℝ} (hm : 0 < m)
    (h : WCC G k univ (univ.image (block m))) :
    (cutWeight G univ (block m 0) : ℝ) ≤ k (2*m) := by
  have hc : (univ : Finset (Vert m)).card = 2*m := by simp [Vert]
  have hne : univ.image (block m) ≠ {univ} := by
    intro heq
    have h0 : block m 0 ∈ univ.image (block m) := mem_image_of_mem _ (mem_univ _)
    rw [heq, mem_singleton] at h0
    have hh := card_block m 0
    rw [h0, hc] at hh
    omega
  obtain ⟨A, ha, cheap, hsep⟩ := h.first_cut hne
  have hb := side_is_block ha (fun i => hsep _ (mem_image_of_mem _ (mem_univ i)))
  rw [cutWeight_at_block G hb, hc] at cheap
  exact cheap

theorem wcc_internal_gt {m : ℕ} {G : Finset (Link m)} {k : ℕ → ℝ}
    (h : WCC G k univ (univ.image (block m))) (i : Fin 2) (A : Finset (Vert m))
    (ha : eligibleSide (block m i) A) : k m < (cutWeight G (block m i) A : ℝ) := by
  have hi := (h.member (mem_image_of_mem _ (mem_univ i))).2 A ha
  rwa [card_block] at hi

/-- A cut can be tested on its smaller side. -/
theorem all_cuts_of_small {X : Type*} [DecidableEq X] {G : Finset (X × X)}
    {S : Finset X} {t : ℝ}
    (h : ∀ A : Finset X, A.Nonempty → A ⊆ S → A.card ≤ S.card / 2 →
      t < (cutWeight G S A : ℝ)) (A : Finset X) (ha : eligibleSide S A) :
    t < (cutWeight G S A : ℝ) := by
  by_cases hsmall : A.card ≤ S.card / 2
  · exact h A ha.1 ha.2.1 hsmall
  · rw [← cutWeight_complement G ha.2.1]
    refine h _ (sdiff_nonempty.mpr ha.2.2) sdiff_subset ?_
    rw [card_sdiff_of_subset ha.2.1]
    omega

theorem side_is_block_of_no_split {m : ℕ} {A : Finset (Vert m)} (ha : eligibleSide univ A)
    (h : ¬∃ i, eligibleSide (block m i) (A ∩ block m i)) :
    A = block m 0 ∨ A = block m 1 := by
  apply side_is_block ha
  intro i
  by_cases hi : block m i ⊆ A
  · exact .inl hi
  · right
    intro x hx
    refine mem_sdiff.mpr ⟨mem_univ _, fun hxa => h ?_⟩
    exact ⟨i, ⟨x, mem_inter.mpr ⟨hxa, hx⟩⟩, inter_subset_right,
      fun hsub => hi (hsub.trans inter_subset_left)⟩

/-- A cheap cut between blocks is minimum when all within-block cuts
clear the threshold of the merged cluster. -/
theorem block_cut_minimum {m : ℕ} {G : Finset (Link m)} {t : ℝ}
    (cross : (cutWeight G univ (block m 0) : ℝ) ≤ t)
    (inner : ∀ i A, eligibleSide (block m i) A → t < (cutWeight G (block m i) A : ℝ))
    (A : Finset (Vert m)) (ha : eligibleSide univ A) :
    cutWeight G univ (block m 0) ≤ cutWeight G univ A := by
  by_cases h : ∃ i, eligibleSide (block m i) (A ∩ block m i)
  · obtain ⟨i, hi⟩ := h
    have hlt := cross.trans_lt (inner i _ hi)
    have hlt' : cutWeight G univ (block m 0) < cutWeight G (block m i) (A ∩ block m i) := by
      exact_mod_cast hlt
    exact hlt'.le.trans (cutWeight_restrict G (subset_univ _) A)
  · exact (cutWeight_at_block G (side_is_block_of_no_split ha h)).ge

/-- The cut between the blocks qualifies at the root. A cut through either
block must fail the splitting test at both levels of the recursion. -/
theorem wcc_of_cuts {m : ℕ} {G : Finset (Link m)} {k : ℕ → ℝ} (hm : 0 < m)
    (cross : (cutWeight G univ (block m 0) : ℝ) ≤ k (2*m))
    (inner : ∀ (i : Fin 2) (A : Finset (Vert m)), A.Nonempty → A ⊆ block m i →
      A.card ≤ m / 2 → max (k (2*m)) (k m) < (cutWeight G (block m i) A : ℝ)) :
    WCC G k univ (univ.image (block m)) := by
  have hall : ∀ i A, eligibleSide (block m i) A →
      max (k (2*m)) (k m) < (cutWeight G (block m i) A : ℝ) := by
    intro i
    apply all_cuts_of_small
    rw [card_block]
    exact inner i
  have stop (i : Fin 2) : WCC G k (block m i) {block m i} := by
    apply WCC.stop
    rw [card_block]
    exact fun A ha => (max_lt_iff.mp (hall i A ha)).2
  have hs : eligibleSide univ (block m 0) := by
    refine ⟨card_pos.mp (by rwa [card_block]), subset_univ _, ?_⟩
    intro h
    have hh := card_le_card h
    rw [card_block] at hh
    simp [Vert] at hh
    omega
  have him : univ.image (block m) = {block m 0} ∪ {block m 1} := by
    ext B
    simp [Fin.exists_fin_two, eq_comm]
  rw [him]
  refine WCC.split _ _ _ _ hs ?_ ?_ (stop 0) ?_
  · simpa [Vert] using cross
  · exact block_cut_minimum cross (fun i A ha => (max_lt_iff.mp (hall i A ha)).1)
  · rw [sdiff_block_zero]
    exact stop 1

end VoteWeights
