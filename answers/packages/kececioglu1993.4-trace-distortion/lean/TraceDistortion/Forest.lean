module
public import TraceDistortion.Defs

/-! Merging two orders along a parent row, then averaging over stars. -/
@[expose] public noncomputable section
namespace TraceDistortion
open Finset

variable {n r m : ℕ}

private def refineAt (I : Instance n r m) (j : Fin r) (t s : Labels n) (a : ℕ) :=
  a + (univ.filter (fun z => I.row z = j ∧ t z ≤ a)).sup s

private theorem refine_mono (I : Instance n r m) (j : Fin r) (t s : Labels n) :
    StrictMono (refineAt I j t s) := by
  intro a b h
  unfold refineAt
  apply Nat.add_lt_add_of_lt_of_le h
  apply sup_mono
  intro v hv
  obtain ⟨g,e,l⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨g,e,l.trans h.le⟩

private theorem refine_pivot (I : Instance n r m) (t s : Labels n)
    (ht : Ordered I t) (hs : Ordered I s) (v : Fin n) :
    refineAt I (I.row v) t s (t v) = t v + s v := by
  unfold refineAt
  congr 1
  apply le_antisymm
  · apply Finset.sup_le
    intro z hz
    obtain ⟨_,e,l⟩ := mem_filter.mp hz
    rcases lt_trichotomy z v with g|g|g
    · exact (hs z v e g).le
    · subst z; exact le_rfl
    exact False.elim ((ht v z e.symm g).not_ge l)
  exact le_sup (f:=s) (mem_filter.mpr ⟨mem_univ _,rfl,le_rfl⟩)

private theorem combine (I : Instance n r m) (t s : Labels n)
    (ht : Ordered I t) (hs : Ordered I s) (i j : Fin r) (ne : i ≠ j) :
    ∃ z, Ordered I z ∧
    (∀ a b, I.row a ≠ i → I.row b ≠ i → t a = t b → z a = z b) ∧
    (∀ a b, I.row a = i → I.row b = j → s a = s b → z a = z b) := by
  let z := fun a => if I.row a = i then refineAt I j s t (s a) else refineAt I j t s (t a)
  refine ⟨z,?_,?_,?_⟩
  · intro a b e h
    simp only [z,e]
    split
    · exact refine_mono I j s t (hs a b e h)
    exact refine_mono I j t s (ht a b e h)
  · intro a b ha hb hab
    simp only [z,ite_eq_right ha,ite_eq_right hb,hab]
  intro a b ha hb hab
  subst j
  simp only [z,ite_eq_left ha,ite_eq_right ne.symm,hab,refine_pivot I _ _ hs ht,
    refine_pivot I _ _ ht hs,add_comm]

private theorem pair_mono (I : Instance n r m) (p : Fin r × Fin r) (s t : Labels n)
    (h : ∀ a b, I.row a = p.1 → I.row b = p.2 → s a = s b → t a = t b) :
    pairScore I s p ≤ pairScore I t p := by
  unfold pairScore
  apply sum_le_sum
  intro e _
  split
  next g =>
    have hh := h _ _ (congrArg Prod.fst g.1) (congrArg Prod.snd g.1) g.2
    rw [ite_eq_left ⟨g.1,hh⟩]
  split <;> first | exact (I.positive e).le | exact le_rfl

private theorem pair_pos (I : Instance n r m) (t : Labels n) (p : Fin r × Fin r) :
    0 ≤ pairScore I t p := by
  exact sum_nonneg (fun e _ => by split <;> first | exact (I.positive e).le | exact le_rfl)

private theorem pair_sum_all (I : Instance n r m) (t : Labels n) :
    (∑ p ∈ rowPairs r, pairScore I t p) = score I t := by
  unfold pairScore score
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  let p := (I.row (I.left e), I.row (I.right e))
  have h : p ∈ rowPairs r := mem_filter.mpr ⟨mem_univ _,I.different e⟩
  rw [sum_eq_single_of_mem p h]
  · simp [p]
  intro b _ ne
  exact ite_eq_right (fun hn => ne hn.1.symm)

private theorem leaf (F : Finset (Fin r × Fin r)) (hf : Forest F) (hne : F.Nonempty) :
    ∃ p ∈ F, ∃ i j, i ≠ j ∧ (p = (i,j) ∨ p = (j,i)) ∧
      ∀ b ∈ F.erase p, b.1 ≠ i ∧ b.2 ≠ i := by
  obtain ⟨sub,H,hH⟩ := hf
  obtain ⟨⟨a,b⟩,hp,hm⟩ := exists_max_image F (fun p => max (H p.1) (H p.2)) hne
  have hab : a < b := (mem_filter.mp (sub hp)).2
  have main (i j) (h : H j < H i) (he : (a,b) = (i,j) ∨ (a,b) = (j,i)) :
      ∀ p ∈ F.erase (a,b), p.1 ≠ i ∧ p.2 ≠ i := by
    have high : max (H a) (H b) = H i := by
      rcases he with g|g <;> simp only [Prod.mk.injEq] at g <;> simp [g.1,g.2,h.le]
    have hk (k) (h1 : k ≠ i) (h2 : H k ≤ H i) (h3 : (i,k) ∈ F ∨ (k,i) ∈ F) : k = j := by
      have hj : (i,j) ∈ F ∨ (j,i) ∈ F := by
        rcases he with heq|heq
        · left; rwa [← heq]
        right; rwa [← heq]
      apply card_le_one.mp (hH i)
      · exact mem_filter.mpr ⟨mem_univ _,lt_of_le_of_ne h2 (fun e => h1 (H.injective e)),h3⟩
      exact mem_filter.mpr ⟨mem_univ _,h,hj⟩
    rintro ⟨c,d⟩ hcd
    obtain ⟨hne,hp'⟩ := mem_erase.mp hcd
    have hlt : c < d := (mem_filter.mp (sub hp')).2
    have hle : max (H c) (H d) ≤ H i := (hm _ hp').trans_eq high
    simp only
    constructor
    · rintro rfl
      have hd := hk d hlt.ne' (le_of_max_le_right hle) (.inl hp')
      subst d
      rcases he with g|g <;> simp only [Prod.mk.injEq] at g <;> obtain ⟨rfl,rfl⟩ := g
      · exact hne rfl
      · exact hlt.asymm hab
    · rintro rfl
      have hc := hk c hlt.ne (le_of_max_le_left hle) (.inr hp')
      subst c
      rcases he with g|g <;> simp only [Prod.mk.injEq] at g <;> obtain ⟨rfl,rfl⟩ := g
      · exact hlt.asymm hab
      · exact hne rfl
  rcases lt_or_gt_of_ne (H.injective.ne hab.ne) with h|h
  · exact ⟨(a,b),hp,b,a,hab.ne',.inr rfl,main b a h (.inr rfl)⟩
  exact ⟨(a,b),hp,a,b,hab.ne,.inl rfl,main a b h (.inl rfl)⟩

private theorem subforest {F G : Finset (Fin r × Fin r)} (hf : Forest F) (h : G ⊆ F) :
    Forest G := by
  obtain ⟨sub,H,hH⟩ := hf
  refine ⟨Subset.trans h sub,H,fun i => le_trans (card_le_card ?_) (hH i)⟩
  intro j hj
  obtain ⟨u,a,b⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨u,a,b.imp (@h _) (@h _)⟩

private theorem realize (I : Instance n r m) (w : Fin r × Fin r → ℚ)
    (hw : ∀ ij ∈ rowPairs r, pairBest I ij (w ij)) (F : Finset (Fin r × Fin r))
    (hF : Forest F) : ∃ t, Ordered I t ∧ ∀ p ∈ F, w p ≤ pairScore I t p := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases hn : F.Nonempty
    · obtain ⟨p,hp,i,j,ne,ep,alone⟩ := leaf F hF hn
      obtain ⟨t,ht,hold⟩ := ih _ (erase_ssubset hp) (subforest hF (erase_subset _ _))
      obtain ⟨s,hs,ws⟩ := (hw p (hF.1 hp)).1
      obtain ⟨z,hz,keep,new⟩ := combine I t s ht hs i j ne
      refine ⟨z,hz,fun q hq => ?_⟩
      by_cases eq : q = p
      · subst q
        rw [←ws]
        apply pair_mono
        rcases ep with rfl|rfl
        · exact new
        exact fun a b u v g => (new b a v u g.symm).symm
      have h := mem_erase.mpr ⟨eq,hq⟩
      obtain ⟨u,v⟩ := alone q h
      exact (hold q h).trans (pair_mono I q t z (fun a b ha hb =>
        keep a b (ha ▸ u) (hb ▸ v)))
    refine ⟨Fin.val,fun _ _ _ h => h,?_⟩
    simp [not_nonempty_iff_eq_empty.mp hn]

private def starAt (i : Fin r) := (rowPairs r).filter fun p => p.1 = i ∨ p.2 = i

private theorem star_forest (i : Fin r) : Forest (starAt i) := by
  let lo : Fin r := ⟨0,by have := i.isLt; omega⟩
  let e := Equiv.swap i lo
  refine ⟨filter_subset _ _,e,fun j => ?_⟩
  have same (k) (hk : k ∈ univ.filter fun k =>
      e k < e j ∧ ((j,k) ∈ starAt i ∨ (k,j) ∈ starAt i)) : k = i := by
    obtain ⟨_,he,h⟩ := mem_filter.mp hk
    have hn : j ≠ i := by
      rintro rfl
      have h0 : (e j).val = 0 := by simp [e,lo]
      omega
    rcases h with h|h
    · exact (mem_filter.mp h).2.resolve_left hn
    exact (mem_filter.mp h).2.resolve_right hn
  exact card_le_one.mpr (fun a ha b hb => (same a ha).trans (same b hb).symm)

theorem forest_certificate {n r m : ℕ} (I : Instance n r m) (w : Fin r × Fin r → ℚ)
    (pairwise : ∀ ij ∈ rowPairs r, pairBest I ij (w ij)) (_hr : 2 ≤ r)
    (F : Finset (Fin r × Fin r)) (hf : Forest F)
    (best : ∀ G, Forest G → ∑ ij ∈ G, w ij ≤ ∑ ij ∈ F, w ij) :
    (∃ t, Ordered I t ∧ ∑ ij ∈ F, w ij ≤ score I t) ∧
    (∀ t, Ordered I t → score I t ≤ ∑ ij ∈ rowPairs r, w ij) ∧
    2 * (∑ ij ∈ rowPairs r, w ij) ≤ r * (∑ ij ∈ F, w ij) ∧
    (∀ (a : ℕ) (cover : Fin a → Finset (Fin r × Fin r)),
      (∀ j, Forest (cover j)) → (∀ ij ∈ rowPairs r, 0 < w ij → ∃ j, ij ∈ cover j) →
      ∑ ij ∈ rowPairs r, w ij ≤ a * (∑ ij ∈ F, w ij)) := by
  have hn (p) (hp : p ∈ rowPairs r) : 0 ≤ w p := by
    obtain ⟨s,_,hs⟩ := (pairwise _ hp).1
    exact (pair_pos I s p).trans_eq hs
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨t,ht,ht'⟩ := realize I w pairwise F hf
    refine ⟨t,ht,?_⟩
    rw [←pair_sum_all]
    exact (sum_le_sum ht').trans
      (sum_le_sum_of_subset_of_nonneg hf.1 (fun p _ _ => pair_pos I t p))
  · intro t ht
    rw [←pair_sum_all]
    exact sum_le_sum (fun p hp => (pairwise p hp).2 t ht)
  · have h := sum_le_sum (s := univ) (fun i _ => best (starAt i) (star_forest i))
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    apply le_trans _ h
    simp only [starAt,sum_filter]
    rw [sum_comm (s:=univ),mul_sum]
    apply sum_le_sum
    rintro ⟨a,b⟩ hp
    have ne : a ≠ b := (show a < b from (mem_filter.mp hp).2).ne
    have hc : (univ.filter fun i : Fin r => a = i ∨ b = i) = {a,b} := by
      ext i; simp [eq_comm]
    rw [←sum_filter,hc,sum_pair ne,two_mul]
  intro a cover hfor covers
  have h := sum_le_sum (s := univ) (fun j _ => best (cover j) (hfor j))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  apply le_trans _ h
  have eq (j) : (∑ p ∈ cover j, w p) =
      ∑ p ∈ rowPairs r, (if p ∈ cover j then w p else 0) := by
    rw [sum_ite_mem,inter_eq_right.mpr (hfor j).1]
  simp_rw [eq]
  rw [sum_comm (s:=univ)]
  apply sum_le_sum
  intro p hp
  have nn (j) (_ : j ∈ univ) : 0 ≤ if p ∈ cover j then w p else 0 := by
    split <;> first | exact hn p hp | exact le_rfl
  by_cases hpos : 0 < w p
  · obtain ⟨j,hj⟩ := covers p hp hpos
    simpa only [ite_eq_left hj] using single_le_sum nn (mem_univ j)
  exact (le_of_not_gt hpos).trans (sum_nonneg nn)

end TraceDistortion
