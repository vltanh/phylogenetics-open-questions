module

public import BiconvexInput.Schedule

@[expose] public section
namespace BiconvexInput
open Finset

theorem mark_rule {m : ℕ} (n : ℕ) (l r f : Fin m → ℕ) (j : ℕ) :
    marked n l r f j ↔
      (∃ x, f x = n ∧ l x ≤ j ∧ j ≤ r x) ∨
      (∃ x, j < f x ∧ marked n l r f (f x) ∧ l x ≤ j) := by
  constructor
  · intro h
    cases h with
    | skip x _ a b c => exact Or.inl ⟨x,a,b,c⟩
    | extend x _ a b c => exact Or.inr ⟨x,c,a,b⟩
  · rintro (⟨x,a,b,c⟩|⟨x,a,b,c⟩)
    · exact .skip x j a b c
    · exact .extend x j b c a

theorem marked_owner {m n : ℕ} (l r f : Fin m → ℕ)
    (valid : ∀ i, l i ≤ r i ∧ r i < n) (ok : schedule n l r univ f)
    (j : ℕ) (hj : marked n l r f j) :
    j < n ∧ ∃ y, f y = j ∧ ∀ k, j ≤ k → k ≤ r y → marked n l r f k := by
  induction hj with
  | skip x j e a b =>
    have sm := lt_of_le_of_lt b (valid x).2
    obtain ⟨y,_,fy,ry⟩ := ok.2.2 x (mem_univ _) j a b (by omega)
    exact ⟨sm,y,fy,fun k lo hi => .skip x k e (a.trans lo) (hi.trans ry)⟩
  | extend x j old a sm ih =>
    obtain ⟨lt,w,fw,rest⟩ := ih
    obtain rfl := ok.2.1 x (mem_univ _) w (mem_univ _) lt fw.symm
    have e := (ok.1 _ (mem_univ _)).resolve_right lt.ne
    obtain ⟨y,_,fy,ry⟩ := ok.2.2 _ (mem_univ _) j a (sm.le.trans e.2) sm
    refine ⟨sm.trans lt,y,fy,?_⟩
    intro k lo hi
    rcases lt_or_ge k (f x) with h|h
    · exact .extend x k old (a.trans lo) h
    · exact rest k h (hi.trans ry)

theorem sweep_covers {m n : ℕ} (l r f : Fin m → ℕ)
    (valid : ∀ i, l i ≤ r i ∧ r i < n) (ok : schedule n l r univ f) :
    Covers (intervals n l r) (rowCover n l r f) (colCover n l r f) := by
  classical
  intro x j edge
  by_cases skip : f x = n
  · exact Or.inr (mem_filter.mpr ⟨mem_univ _,marked.skip x j.val skip edge.1 edge.2⟩)
  have sm := lt_of_le_of_lt ((ok.1 x (mem_univ _)).resolve_right skip).2 (valid x).2
  by_cases hit : marked n l r f (f x)
  · obtain ⟨_,y,fy,rest⟩ := marked_owner l r f valid ok _ hit
    obtain rfl := ok.2.1 x (mem_univ _) y (mem_univ _) sm fy.symm
    right
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases lt_or_ge j.val (f x) with h|h
    · exact marked.extend x j.val hit edge.1 h
    · exact rest j.val h edge.2
  · exact Or.inl (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,sm⟩,hit⟩)

theorem sweep_size {m n : ℕ} (l r f : Fin m → ℕ)
    (valid : ∀ i, l i ≤ r i ∧ r i < n) (ok : schedule n l r univ f) :
    (rowCover n l r f).card + (colCover n l r f).card = (matched n f).card := by
  classical
  let s := (matched n f).filter (fun x => marked n l r f (f x))
  have eq : (colCover n l r f).image Fin.val = s.image f := by
    ext j
    constructor
    · intro hj
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
      have hit : marked n l r f k.val := (mem_filter.mp hk).2
      obtain ⟨sm,x,e,_⟩ := marked_owner l r f valid ok _ hit
      exact mem_image.mpr ⟨x,mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,e.symm ▸ sm⟩,e.symm ▸ hit⟩,e⟩
    · intro hj
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
      have e : f x < n := (mem_filter.mp (mem_filter.mp hx).1).2
      exact mem_image.mpr ⟨⟨f x,e⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩,rfl⟩
  have inj : Set.InjOn f ↑s := by
    intro x hx y _ e
    exact ok.2.1 x (mem_univ _) y (mem_univ _) (mem_filter.mp (mem_filter.mp hx).1).2 e
  have size := congrArg Finset.card eq
  rw [card_image_of_injective _ Fin.val_injective,card_image_of_injOn inj] at size
  rw [size,add_comm]
  exact card_filter_add_card_filter_not (fun x => marked n l r f (f x))

theorem schedule_bound {m n : ℕ} (l r f : Fin m → ℕ)
    (ok : schedule n l r univ f) (A : Finset (Fin m)) (B : Finset (Fin n))
    (cover : Covers (intervals n l r) A B) :
    (matched n f).card ≤ A.card+B.card := by
  classical
  let s := (matched n f).filter (fun x => x ∉ A)
  have subset : s.image f ⊆ B.image Fin.val := by
    intro j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    have e : f x < n := (mem_filter.mp (mem_filter.mp hx).1).2
    have mem := cover x ⟨f x,e⟩ ((ok.1 x (mem_univ _)).resolve_right e.ne)
    exact mem_image.mpr ⟨_,mem.resolve_left (mem_filter.mp hx).2,rfl⟩
  have inj : Set.InjOn f ↑s := by
    intro x hx y _ e
    exact ok.2.1 x (mem_univ _) y (mem_univ _) (mem_filter.mp (mem_filter.mp hx).1).2 e
  have size := card_le_card subset
  rw [card_image_of_injective _ Fin.val_injective,card_image_of_injOn inj] at size
  rw [← card_filter_add_card_filter_not (s := matched n f) (fun x => x ∈ A)]
  exact Nat.add_le_add (card_le_card fun _ hx => (mem_filter.mp hx).2) size

theorem compact_cover {m n : ℕ} (l r : Fin m → ℕ)
    (valid : ∀ i, l i ≤ r i ∧ r i < n) :
    ∃ f, schedule n l r univ f ∧
      Covers (intervals n l r) (rowCover n l r f) (colCover n l r f) ∧
      CoverNumber (intervals n l r) ((rowCover n l r f).card + (colCover n l r f).card) := by
  obtain ⟨f,ok⟩ := greedy_schedule n l r univ
  have c := sweep_covers l r f valid ok
  refine ⟨f,ok,c,⟨_,_,c,rfl⟩,?_⟩
  rw [sweep_size l r f valid ok]
  exact schedule_bound l r f ok

end BiconvexInput
