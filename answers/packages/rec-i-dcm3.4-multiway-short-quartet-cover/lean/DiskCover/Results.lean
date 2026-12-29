import DiskCover.Defs

open scoped BigOperators Classical

namespace DiskCover

theorem representative_stable {α : Type*} [LinearOrder α] (cost other : α → ℝ)
    (A C : Finset α) (x : α) (shift : ℝ)
    (hs : C ⊆ A) (hx : x ∈ C) (hbest : bestLeaf cost A x)
    (hshift : ∀ y ∈ C, other y = cost y + shift) :
    bestLeaf other C x := by
  refine ⟨hx, fun y hy => ?_⟩
  rw [hshift x hx, hshift y hy]
  rcases hbest.2 y (hs hy) with less | ⟨equal, order⟩
  · exact Or.inl (add_lt_add_left less _)
  · exact Or.inr ⟨congrArg (· + shift) equal, order⟩

theorem adjacent_short_quartets {α : Type*} [DecidableEq α]
    (a b c d e left right : α)
    (hdistinct : ({a, b, c, d, e} : Finset α).card = 5)
    (hleft : left ∈ ({a, b} : Finset α))
    (hright : right ∈ ({d, e} : Finset α)) :
    (({a, b, c, right} : Finset α) ∩ {left, c, d, e}).card = 3 := by
  have pairwise : ({a, b, c, d, e} : Finset α).card =
      (if a ∈ ({b, c, d, e} : Finset α) then 0 else 1) +
      (if b ∈ ({c, d, e} : Finset α) then 0 else 1) +
      (if c ∈ ({d, e} : Finset α) then 0 else 1) +
      (if d = e then 0 else 1) + 1 := by
    simp only [Finset.card_insert_eq_ite, Finset.mem_singleton, Finset.card_singleton]
    split_ifs <;> omega
  rw [hdistinct] at pairwise
  have h₁ : a ∉ ({b,c,d,e} : Finset α) := by by_contra h; simp [h] at pairwise; split_ifs at pairwise <;> omega
  have h₂ : b ∉ ({c,d,e} : Finset α) := by by_contra h; simp [h] at pairwise; split_ifs at pairwise <;> omega
  have h₃ : c ∉ ({d,e} : Finset α) := by by_contra h; simp [h] at pairwise; split_ifs at pairwise <;> omega
  have h₄ : d ≠ e := by intro h; simp [h] at pairwise; split_ifs at pairwise <;> omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h₁ h₂ h₃
  simp only [Finset.mem_insert, Finset.mem_singleton] at hleft hright
  rcases hleft with rfl | rfl <;> rcases hright with rfl | rfl <;>
    simp [h₁.1, h₁.2.1, h₁.2.2.1, h₁.2.2.2,
      h₂.1, h₂.2.1, h₂.2.2, h₃.1, h₃.2, h₄,
      Ne.symm h₁.1, Ne.symm h₁.2.1, Ne.symm h₁.2.2.1, Ne.symm h₁.2.2.2,
      Ne.symm h₂.1, Ne.symm h₂.2.1, Ne.symm h₂.2.2, Ne.symm h₃.1, Ne.symm h₃.2,
      Ne.symm h₄, Finset.insert_comm]

private theorem below_depth {n taxa : ℕ} (T : RootedBags n taxa) {u v : Fin n}
    (h : T.below u v) : T.depth u ≤ T.depth v := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih =>
    exact ih.trans (hstep.2 ▸ (T.parent_lower _ hstep.1).le)

private theorem below_parent {n taxa : ℕ} (T : RootedBags n taxa) {u v : Fin n}
    (h : T.below u v) (hne : v ≠ u) : T.below u (T.parent v) := by
  cases h with
  | refl => exact False.elim (hne rfl)
  | tail earlier step => exact step.2.symm ▸ earlier

private theorem across {n taxa : ℕ} (T : RootedBags n taxa) (v a b : Fin n)
    (adj : T.adjacent a b) (hout : ¬T.below v a) (hin : T.below v b) :
    a = T.parent v ∧ b = v := by
  rcases adj with h | h
  · exact False.elim (hout (Relation.ReflTransGen.tail hin h))
  · by_cases same : b = v
    · exact ⟨same ▸ h.2.symm, same⟩
    · exact False.elim (hout (h.2 ▸ below_parent T hin same))

private theorem walk_across {n taxa : ℕ} (T : RootedBags n taxa) (v : Fin n) (x : Fin taxa)
    {a b : Fin n} (walk : Relation.ReflTransGen
      (fun u w => T.adjacent u w ∧ x ∈ T.bag u ∧ x ∈ T.bag w) a b)
    (hout : ¬T.below v a) (hin : T.below v b) :
    x ∈ T.bag v ∧ x ∈ T.bag (T.parent v) := by
  induction walk with
  | refl => exact False.elim (hout hin)
  | @tail middle current _ step ih =>
    by_cases coming : T.below v middle
    · exact ih coming
    · obtain ⟨hparent, hv⟩ := across T v middle current step.1 coming hin
      exact ⟨hv ▸ step.2.2, hparent ▸ step.2.1⟩

theorem cut_side_intersection {n taxa : ℕ} (T : RootedBags n taxa)
    (connected : T.connectedOccurrences) (v : Fin n) (hv : v ≠ T.root) :
    ((Finset.univ.filter fun u => T.below v u).biUnion T.bag) ∩
      ((Finset.univ.filter fun u => ¬ T.below v u).biUnion T.bag) =
        T.boundary v := by
  ext x
  simp only [RootedBags.boundary, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨t, ht, hx⟩, ⟨u, hu, hy⟩⟩
    exact walk_across T v x (connected x u t hy hx) hu ht
  · intro hx
    have outside : ¬ T.below v (T.parent v) := fun h =>
      (not_le_of_gt (T.parent_lower v hv)) (below_depth T h)
    exact ⟨⟨v, Relation.ReflTransGen.refl, hx.1⟩, ⟨T.parent v, outside, hx.2⟩⟩

theorem every_bag_retained {n taxa : ℕ} (T : RootedBags n taxa)
    (cuts : Finset (Fin n)) (v : Fin n) :
    ∃ r ∈ T.tops cuts, T.bag v ⊆ T.disk cuts r := by
  refine ⟨T.top cuts v, Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩, ?_⟩
  intro x hx
  exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, hx⟩

theorem minimum_number_of_disks_from_cap {n taxa : ℕ} (T : RootedBags n taxa)
    (covers : T.coversTaxa) (cap : ℕ)
    (cuts : Finset (Fin n)) (hfit : T.feasible cap cuts) :
    taxa ≤ cap * (T.tops cuts).card := by
  have cover : (Finset.univ : Finset (Fin taxa)) ⊆ (T.tops cuts).biUnion (T.disk cuts) := by
    intro x _
    obtain ⟨v, hv⟩ := covers x
    obtain ⟨r, hr, carry⟩ := every_bag_retained T cuts v
    exact Finset.mem_biUnion.mpr ⟨r, hr, carry hv⟩
  calc
    taxa = (Finset.univ : Finset (Fin taxa)).card := by simp
    _ ≤ ((T.tops cuts).biUnion (T.disk cuts)).card := Finset.card_le_card cover
    _ ≤ ∑ r ∈ T.tops cuts, (T.disk cuts r).card := Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ T.tops cuts, cap := Finset.sum_le_sum (fun r hr => hfit.2 r hr)
    _ = _ := by simp [Nat.mul_comm]

theorem overlap_bound_from_count {I : Type*} [Fintype I] (cut : Finset I)
    (refs total disks : ℕ) (shared : I → ℕ)
    (hcount : refs = total + ∑ v ∈ cut, shared v) (htops : disks = cut.card + 1)
    (hshared : ∀ v ∈ cut, shared v ≤ 3) :
    refs ≤ total + 3 * (disks - 1) := by
  rw [hcount, htops, Nat.add_sub_cancel]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _v ∈ cut, 3 := Finset.sum_le_sum hshared
    _ = _ := by simp [Nat.mul_comm]

theorem child_option_dominance (bestClosed bestOpen oldClosed oldOpen shared : ℕ)
    (oldCut : Bool) (count : bestClosed ≤ oldClosed)
    (tie : bestClosed = oldClosed → bestOpen ≤ oldOpen) :
    let bestCut := oldCut || decide (bestClosed < oldClosed)
    (bestClosed + (if bestCut then 1 else 0)) ≤ oldClosed + (if oldCut then 1 else 0) ∧
      (if bestCut then 0 else bestOpen - shared) ≤ (if oldCut then 0 else oldOpen - shared) := by
  cases oldCut with
  | false =>
    by_cases improve : bestClosed < oldClosed
    · simp [improve]
    · have equal : bestClosed = oldClosed := by omega
      simp [equal, Nat.sub_le_sub_right (tie equal) shared]
  | true =>
    simp [count]

theorem two_child_greedy {α : Type*} [DecidableEq α]
    (cap base a b : ℕ) (x y : α) (ne : x ≠ y) (hcap : base ≤ cap) :
    let occupied (cut : Finset α) := base + (if x ∈ cut then 0 else a) + (if y ∈ cut then 0 else b)
    let chosen := chooseCuts cap base [(a, x), (b, y)]
    occupied chosen ≤ cap ∧
      ∀ cut : Finset α, cut ⊆ {x,y} → occupied cut ≤ cap →
        chosen.card ≤ cut.card ∧ (chosen.card = cut.card → occupied chosen ≤ occupied cut) := by
  let occupied (cut : Finset α) := base + (if x ∈ cut then 0 else a) + (if y ∈ cut then 0 else b)
  let chosen := chooseCuts cap base [(a, x), (b, y)]
  have both : occupied ({x,y} : Finset α) = base := by simp [occupied]
  have first : occupied ({x} : Finset α) = base + b := by simp [occupied, Ne.symm ne]
  have second : occupied ({y} : Finset α) = base + a := by simp [occupied, ne]
  have none : occupied ∅ = base + a + b := by simp [occupied]
  have kind (cut : Finset α) (sub : cut ⊆ {x,y}) :
      cut = ∅ ∨ cut = {x} ∨ cut = {y} ∨ cut = {x,y} := by
    by_cases hx : x ∈ cut <;> by_cases hy : y ∈ cut
    · exact Or.inr (Or.inr (Or.inr (Finset.Subset.antisymm sub (by simp [Finset.insert_subset_iff, hx, hy]))))
    · refine Or.inr (Or.inl (Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr hx)))
      intro z hz
      rcases Finset.mem_insert.mp (sub hz) with rfl | eq
      · simp
      · exact False.elim (hy (Finset.mem_singleton.mp eq ▸ hz))
    · refine Or.inr (Or.inr (Or.inl (Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr hy))))
      intro z hz
      rcases Finset.mem_insert.mp (sub hz) with rfl | mem
      · exact False.elim (hx hz)
      · exact mem
    · refine Or.inl (Finset.eq_empty_iff_forall_notMem.mpr fun z hz => ?_)
      rcases Finset.mem_insert.mp (sub hz) with rfl | eq
      · exact hx hz
      · exact hy (Finset.mem_singleton.mp eq ▸ hz)
  have optimalCases :
      occupied chosen ≤ cap ∧ ∀ cut : Finset α,
        (cut = ∅ ∨ cut = {x} ∨ cut = {y} ∨ cut = {x,y}) → occupied cut ≤ cap →
        chosen.card ≤ cut.card ∧ (chosen.card = cut.card → occupied chosen ≤ occupied cut) := by
    constructor
    · dsimp [chosen]
      simp only [chooseCuts]
      split_ifs <;> simp [*]
    · intro cut hcut fit
      rcases hcut with rfl | rfl | rfl | rfl <;>
        simp only [none, first, second, both] at fit ⊢ <;>
        dsimp [chosen] <;> simp only [chooseCuts] <;>
        split_ifs <;> simp [*] <;> omega
  exact ⟨optimalCases.1, fun cut subset fit => optimalCases.2 cut (kind cut subset) fit⟩

theorem child_union_growth {n taxa : ℕ} (T : RootedBags n taxa)
    (connected : T.connectedOccurrences) (v : Fin n)
    (left right : Finset (Fin n)) (vl : v ∈ left) (pr : T.parent v ∈ right)
    (leftSide : ∀ u ∈ left, T.below v u) (rightSide : ∀ u ∈ right, ¬T.below v u) :
    ((left.biUnion T.bag) ∪ (right.biUnion T.bag)).card =
      (right.biUnion T.bag).card + ((left.biUnion T.bag).card - (T.boundary v).card) := by
  have inter : (left.biUnion T.bag) ∩ (right.biUnion T.bag) = T.boundary v := by
    apply Finset.Subset.antisymm
    · intro x hx
      obtain ⟨xu, xv⟩ := Finset.mem_inter.mp hx
      obtain ⟨u, hu, xu⟩ := Finset.mem_biUnion.mp xu
      obtain ⟨w, hw, xw⟩ := Finset.mem_biUnion.mp xv
      exact Finset.mem_inter.mpr (walk_across T v x (connected x w u xw xu)
        (rightSide w hw) (leftSide u hu))
    · intro x hx
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨v, vl, (Finset.mem_inter.mp hx).1⟩,
          Finset.mem_biUnion.mpr ⟨T.parent v, pr, (Finset.mem_inter.mp hx).2⟩⟩
  have lower : (T.boundary v).card ≤ (left.biUnion T.bag).card := by
    rw [← inter]
    exact Finset.card_le_card Finset.inter_subset_left
  have identity := Finset.card_union_add_card_inter (left.biUnion T.bag) (right.biUnion T.bag)
  rw [inter] at identity
  omega

private theorem topAux_stops {n taxa : ℕ} (T : RootedBags n taxa) (cuts : Finset (Fin n))
    (fuel : ℕ) (v : Fin n) (h : T.depth v < fuel) :
    T.topAux cuts fuel v = T.root ∨ T.topAux cuts fuel v ∈ cuts := by
  induction fuel generalizing v with
  | zero => omega
  | succ fuel ih =>
    by_cases stop : v = T.root ∨ v ∈ cuts
    · simp [RootedBags.topAux, stop]
    · have smaller := T.parent_lower v (fun e => stop (Or.inl e))
      have move : T.depth (T.parent v) < fuel := by omega
      simpa [RootedBags.topAux, stop] using ih (T.parent v) move

theorem disk_component_count {n taxa : ℕ} (T : RootedBags n taxa)
    (cuts : Finset (Fin n)) (hroot : T.root ∉ cuts) :
    (T.tops cuts).card = cuts.card + 1 := by
  have tips : T.tops cuts = insert T.root cuts := by
    ext v
    simp only [RootedBags.tops, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨u, rfl⟩
      exact topAux_stops T cuts n u (T.depth_lt u)
    · intro stop
      refine ⟨v, ?_⟩
      cases n with
      | zero => exact v.elim0
      | succ fuel => simp [RootedBags.top, RootedBags.topAux, stop]
  rw [tips, Finset.card_insert_of_notMem hroot]

end DiskCover
