module

public import VoteWeights.Cuts

public noncomputable section

namespace VoteWeights

open Finset
open scoped Classical

theorem card_block_filter {m : ℕ} (i : Fin 2) (p : Fin m → Prop) [DecidablePred p] :
    ((block m i).filter (fun x => p x.2)).card = (univ.filter p).card := by
  refine card_bij' (fun x _ => x.2) (fun y _ => (i, y)) ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
  · intro y hy
    exact mem_filter.mpr ⟨mem_block.mpr rfl, (mem_filter.mp hy).2⟩
  · intro x hx
    exact Prod.ext (mem_block.mp (mem_filter.mp hx).1).symm rfl
  · intro y _
    rfl

theorem card_permitted_none {m r : ℕ} (f : Fin m → Option (Fin r)) (i : Fin 2)
    {x : Vert m} (hf : f x.2 = none) :
    ((block m i).filter (fun y => permitted f x y)).card = m := by
  rw [filter_true_of_mem (p := fun y => permitted f x y) (fun _ _ => Or.inl hf), card_block]

theorem card_permitted_some {m r : ℕ} (f : Fin m → Option (Fin r))
    {i : Fin 2} {x : Vert m} {j : Fin r} (hx : x ∈ block m i) (hf : f x.2 = some j) :
    ((block m i).filter (fun y => permitted f x y)).card =
      (univ.filter (fun v => f v = none)).card + (univ.filter (fun v => f v = some j)).card := by
  have heq : (block m i).filter (fun y => permitted f x y) =
      (block m i).filter (fun y => f y.2 = none ∨ f y.2 = some j) := by
    apply filter_congr
    intro y hy
    simp [permitted, hf, mem_block.mp hx, mem_block.mp hy, eq_comm]
  rw [heq, card_block_filter i (fun v => f v = none ∨ f v = some j), filter_or]
  apply card_union_of_disjoint
  rw [disjoint_left]
  intro y ha hb
  have h := (mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2
  cases h

theorem card_cutPool_singleton {m r : ℕ} (f : Fin m → Option (Fin r))
    {i : Fin 2} {x : Vert m} (hx : x ∈ block m i) :
    (cutPool f (block m i) {x}).card =
      ((block m i).filter (fun y => permitted f x y)).card - 1 := by
  rw [card_cutPool_eq_sum, sum_singleton, sdiff_singleton_eq_erase, filter_erase,
    card_erase_of_mem]
  exact mem_filter.mpr ⟨hx, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩

theorem card_cutPool_singleton_none {m r : ℕ} (f : Fin m → Option (Fin r))
    {i : Fin 2} {x : Vert m} (hx : x ∈ block m i) (hf : f x.2 = none) :
    (cutPool f (block m i) {x}).card = m - 1 := by
  rw [card_cutPool_singleton f hx, card_permitted_none f i hf]

theorem card_cutPool_singleton_some {m r : ℕ} (f : Fin m → Option (Fin r))
    {i : Fin 2} {x : Vert m} {j : Fin r} (hx : x ∈ block m i) (hf : f x.2 = some j) :
    (cutPool f (block m i) {x}).card =
      (univ.filter (fun v => f v = none)).card +
      (univ.filter (fun v => f v = some j)).card - 1 := by
  rw [card_cutPool_singleton f hx, card_permitted_some f hx hf]

/-- Each vertex has at least `D` permitted partners in its own block
including itself, at most `A.card` of them on the chosen side. -/
theorem card_cutPool_degree_bound {m r : ℕ} (f : Fin m → Option (Fin r))
    {i : Fin 2} {A : Finset (Vert m)} {D : ℕ} (ha : A ⊆ block m i)
    (hm : D ≤ m) (hD : ∀ j, D ≤ (univ.filter (fun v => f v = none)).card +
      (univ.filter (fun v => f v = some j)).card) :
    A.card * (D - A.card) ≤ (cutPool f (block m i) A).card := by
  rw [card_cutPool_eq_sum]
  calc
    _ = ∑ _x ∈ A, (D - A.card) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro x hx
      have h : D ≤ ((block m i).filter (fun y => permitted f x y)).card := by
        cases hf : f x.2 with
        | none => rwa [card_permitted_none f i hf]
        | some j => rw [card_permitted_some f (ha hx) hf]; exact hD j
      refine (Nat.sub_le_sub_right h _).trans ((le_card_sdiff A _).trans ?_)
      apply card_le_card
      intro y hy
      obtain ⟨hy, hn⟩ := mem_sdiff.mp hy
      obtain ⟨hy, hp⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hy, hn⟩, hp⟩

/-- Count crossing pairs touching an abstainer, separating those whose
endpoint in the chosen side abstains from those whose other endpoint abstains. -/
theorem card_cutPool_abstain_pairs {m r : ℕ} (f : Fin m → Option (Fin r))
    {i : Fin 2} {A : Finset (Vert m)} (ha : A ⊆ block m i) :
    let j := (A.filter (fun x => f x.2 = none)).card
    let H := (univ.filter (fun v => f v = none)).card
    j * (m - A.card) + (A.card - j) * (H - j) ≤ (cutPool f (block m i) A).card := by
  let P : Vert m → Prop := fun x => f x.2 = none
  let H := (univ.filter (fun v => f v = none)).card
  let j := (A.filter P).card
  let S := block m i
  have hc : (S \ A).card = m - A.card := by rw [card_sdiff_of_subset ha, card_block]
  have hout : ((S \ A).filter P).card = H - j := by
    have h : (S \ A).filter P = S.filter P \ A.filter P := by
      ext x
      simp only [mem_filter, mem_sdiff]
      tauto
    rw [h, card_sdiff_of_subset (filter_subset_filter P ha), card_block_filter i
      (fun v => f v = none)]
  have hnon : (A.filter (fun x => ¬P x)).card = A.card - j := by
    have h := card_filter_add_card_filter_not (s := A) P
    unfold j
    omega
  change j * (m - A.card) + (A.card - j) * (H - j) ≤ (cutPool f S A).card
  rw [card_cutPool_eq_sum, ← sum_filter_add_sum_filter_not A P]
  apply Nat.add_le_add
  · exact le_of_eq (sum_const_nat (fun x hx => by
      rw [filter_true_of_mem (p := fun y => permitted f x y)
        (fun _ _ => Or.inl (mem_filter.mp hx).2)]
      exact hc)).symm
  · rw [← hnon]
    calc
      _ = ∑ _x ∈ A.filter (fun x => ¬ P x), (H - j) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro x _
        rw [← hout]
        apply card_le_card
        intro y hy
        obtain ⟨hy, h⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨hy, Or.inr (Or.inl h)⟩

theorem abstain_pairs_bound {m s H j : ℕ} (hs : s ≤ m / 2) (hH : H ≤ m)
    (hjs : j ≤ s) (hjH : j ≤ H) :
    s * H ≤ 2 * (j * (m - s) + (s - j) * (H - j)) := by
  have hs' : 2 * s ≤ m := by omega
  have hsm : s ≤ m := by omega
  zify [hsm, hjs, hjH] at hs' hH ⊢
  by_cases hj : 2 * (j : ℤ) ≤ s
  · nlinarith [mul_nonneg (sub_nonneg.mpr hs') (Int.natCast_nonneg j),
      mul_nonneg (sub_nonneg.mpr hj) (Int.natCast_nonneg H)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hH) (sub_nonneg.mpr (le_of_not_ge hj)),
      mul_nonneg (sub_nonneg.mpr hs') (Int.natCast_nonneg s), sq_nonneg ((s : ℤ) - j)]

theorem card_cutPool_abstain_bound {m r : ℕ} (f : Fin m → Option (Fin r))
    {i : Fin 2} {A : Finset (Vert m)} (ha : A ⊆ block m i) (hs : A.card ≤ m / 2) :
    A.card * (univ.filter (fun v => f v = none)).card ≤
      4 * (cutPool f (block m i) A).card := by
  have hH : (univ.filter (fun v => f v = none)).card ≤ m := by
    simpa using card_filter_le univ (fun v => f v = none)
  have hjH : (A.filter (fun x => f x.2 = none)).card ≤
      (univ.filter (fun v => f v = none)).card := by
    rw [← card_block_filter i (fun v => f v = none)]
    exact card_le_card (filter_subset_filter _ ha)
  have h := abstain_pairs_bound hs hH (card_filter_le _ _) hjH
  exact h.trans (Nat.mul_le_mul (by decide) (card_cutPool_abstain_pairs f ha))

end VoteWeights
