module

public import TripletMax.SparseDefs
public import TripletMax.Paths
public import TripletMax.Clades

@[expose] public section

namespace TripletMax

open Finset
variable {w f : Price} {H V : Finset Clade} {A B C X : Clade}

theorem avoid_count (p : Priced w H) (n : ℕ) (A B : Clade)
    (ab : A ⊆ B) (width : B.card - A.card ≤ n) :
    avoid H n A B = safe w A B := by
  induction n generalizing A with
  | zero =>
    have eq : A = B := eq_of_subset_of_card_le ab (by omega)
    subst B
    simp [avoid, ways, safe_same]
  | succ n ih =>
    have replace : ∀ C ∈ between H A B,
        ways A C * avoid H n C B = ways A C * safe w C B := by
      intro C hc
      obtain ⟨_, ac, cb⟩ := mem_filter.mp hc
      have := card_lt_card ac
      rw [ih C cb.1 (by omega)]
    rw [avoid, sum_congr rfl replace, path_partition p A B ab, Nat.add_sub_cancel]

/-- `lem:paths` The compressed path recurrence counts safe extensions. -/
theorem clear_count (p : Priced w H) (ab : A ⊆ B) :
    clearRun H A B = safe w A B := by
  exact avoid_count p _ _ _ ab le_rfl

theorem state_root (X : Clade) (H : Finset Clade) : X ∈ states X H := by
  exact mem_insert_self ..

theorem state_tip (H : Finset Clade) {x : ℕ} (hx : x ∈ X) :
    ({x} : Clade) ∈ states X H := by
  exact mem_insert_of_mem (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hx)))

theorem state_weight (X : Clade) (p : Priced w H) (h : w A ≠ 0) :
    A ∈ states X H := by
  exact mem_insert_of_mem (mem_union_left _ (mem_union_right _ ((p _).mpr h)))

theorem state_pair (X : Clade) (ha : A ∈ H) (hb : B ∈ H) :
    A ∪ B ∈ states X H ∧ A ∩ B ∈ states X H ∧
      (A ∪ B) \ (A ∩ B) ∈ states X H := by
  have h : pairStates (A, B) ⊆ states X H := by
    intro c hc
    exact mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr
      ⟨(A,B), mem_product.mpr ⟨ha,hb⟩, hc⟩))
  exact ⟨h (by simp [pairStates]), h (by simp [pairStates]), h (by simp [pairStates])⟩

/-- `lem:table` Quadratic support bound. -/
theorem state_bound (X : Clade) (H : Finset Clade) :
    (states X H).card ≤ 1 + X.card + H.card + 3 * H.card * H.card := by
  have h : ∀ p : Clade × Clade, (pairStates p).card ≤ 3 := by
    intro p
    exact le_trans (card_insert_le ..) (by
      have := card_insert_le (p.1 ∩ p.2) ({(p.1 ∪ p.2) \ (p.1 ∩ p.2)} : Finset Clade)
      rw [card_singleton] at this
      omega)
  have b : ((H ×ˢ H).biUnion pairStates).card ≤ 3 * H.card * H.card :=
    le_trans card_biUnion_le (le_trans
      (sum_le_sum (fun p _ => h p)) (by
        rw [sum_const, nsmul_eq_mul, card_product]
        change H.card * H.card * 3 ≤ _
        rw [Nat.mul_comm _ 3, Nat.mul_assoc]))
  unfold states
  have c := card_image_le (s := X) (f := fun x => ({x} : Clade))
  exact le_trans (card_insert_le ..) (le_trans (Nat.add_le_add_right (card_union_le ..) _)
    (by have := card_union_le (X.image fun x => ({x} : Clade)) H; omega))

theorem safe_extend (h : A ⊆ B) (x : ℕ) (hx : x ∉ B)
    (path : 0 < safe w A B) (openEnd : B = A ∨ w B = 0) :
    0 < safe w A (insert x B) := by
  rw [safe_iff _ (Finset.ssubset_of_subset_of_ssubset h (ssubset_insert hx))]
  refine ⟨x, mem_sdiff.mpr ⟨mem_insert_self .., fun u => hx (h u)⟩, ?_⟩
  rw [erase_insert hx]
  exact ⟨openEnd, path⟩

theorem paid_extension (sub : A ⊂ B) (path : 0 < safe w A B)
    (t : Tree) (ht : On A t) :
    ∃ s, On B s ∧ price w s = price w t + w B := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    obtain ⟨x, hx, terminal, before⟩ := (safe_iff w sub).mp path
    obtain ⟨xb, xa⟩ := mem_sdiff.mp hx
    have extend : ∀ u, On (B.erase x) u →
        On B (.fork u (.leaf x)) ∧
        price w (.fork u (.leaf x)) = price w u + w B := by
      intro u hu
      have eq : B.erase x ∪ {x} = B := by simp [xb]
      refine ⟨eq ▸ fork_on hu (singleton_on x) (by simp), ?_⟩
      simp only [price, leaves, hu.2, eq, add_zero]
    by_cases h : B.erase x = A
    · exact ⟨_, extend t (h.symm ▸ ht)⟩
    have lt := Finset.ssubset_iff_subset_ne.mpr
      ⟨subset_erase.mpr ⟨sub.1,xa⟩, Ne.symm h⟩
    obtain ⟨s, hs, v⟩ := ih _ (erase_ssubset xb) lt before
    rw [terminal.resolve_left h, add_zero] at v
    exact ⟨_, (extend s hs).1, by rw [(extend s hs).2, v]⟩

theorem safe_start (p : Priced w H) (sub : A ⊆ X) (large : 1 < A.card) :
    ∃ B ∈ states X H, B.Nonempty ∧ B ⊂ A ∧ 0 < safe w B A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < A.card)
    have lt := erase_ssubset hx
    have non : (A.erase x).Nonempty := card_pos.mp (by rw [card_erase_of_mem hx]; omega)
    have sub' := lt.1.trans sub
    by_cases m : A.erase x ∈ states X H
    · refine ⟨_, m, non, lt, (safe_iff w lt).mpr ?_⟩
      exact ⟨x, by simp [hx], .inl rfl, by rw [safe_same]; exact Nat.one_pos⟩
    have big : 1 < (A.erase x).card := by
      have c := card_pos.mpr non
      by_contra h
      obtain ⟨y, ey⟩ := card_eq_one.mp (show (A.erase x).card = 1 by omega)
      exact m (ey.symm ▸ state_tip H (sub' (show y ∈ A.erase x by rw [ey]; simp)))
    obtain ⟨B, hb, nb, b, path⟩ := ih _ lt sub' big
    have z : w (A.erase x) = 0 := by
      by_contra nz
      exact m (state_weight _ p nz)
    have k := safe_extend b.1 x (by simp) path (.inr z)
    rw [insert_erase hx] at k
    exact ⟨_,hb,nb,Finset.ssubset_of_subset_of_ssubset b.1 lt,k⟩

theorem offer_iff (p : Priced w H) (v : ℕ) :
    v ∈ offers w H V f A ↔
      (A.card = 1 ∧ v = 0) ∨
      (∃ B ∈ V, (B.Nonempty ∧ B ⊂ A ∧ 0 < safe w B A) ∧ f B + w A = v) ∨
      (∃ B ∈ V, (B.Nonempty ∧ B ⊂ A ∧ A \ B ∈ V) ∧ f B + f (A \ B) + w A = v) := by
  have test (B : Clade) :
      (B ∈ V ∧ B.Nonempty ∧ B ⊂ A ∧ 0 < clearRun H B A) ↔
      (B ∈ V ∧ B.Nonempty ∧ B ⊂ A ∧ 0 < safe w B A) := by
    by_cases h : B ⊂ A
    · rw [clear_count p h.1]
    · simp [h]
  have left : v ∈ (if A.card = 1 then {0} else (∅ : Finset ℕ)) ↔
      A.card = 1 ∧ v = 0 := by split <;> simp_all
  simp only [offers, mem_union, left, mem_image, mem_filter, test, or_assoc, and_assoc]

theorem has_offer (p : Priced w H) (f : Price) (sub : A ⊆ X) (h : A.Nonempty) :
    (offers w H (states X H) f A).Nonempty := by
  by_cases small : A.card = 1
  · exact ⟨0, (offer_iff p _).mpr (.inl ⟨small, rfl⟩)⟩
  have := card_pos.mpr h
  obtain ⟨B,hb,ok⟩ := safe_start p sub (by omega)
  exact ⟨_, (offer_iff p _).mpr (.inr (.inl ⟨B,hb,ok,rfl⟩))⟩

theorem offer_congr (g : Price) (p : Priced w H)
    (eq : ∀ B ⊂ A, f B = g B) :
    offers w H V f A = offers w H V g A := by
  ext v
  rw [offer_iff p, offer_iff p]
  apply or_congr Iff.rfl
  apply or_congr
  · apply exists_congr
    intro B
    apply and_congr_right
    intro _
    exact and_congr_right fun k => by rw [eq _ k.2.1]
  · apply exists_congr
    intro B
    apply and_congr_right
    intro _
    apply and_congr_right
    intro k
    have s : A \ B ⊂ A := by
      obtain ⟨x,hx⟩ := k.1
      exact ⟨sdiff_subset, fun h => (mem_sdiff.mp (h (k.2.1.1 hx))).2 hx⟩
    rw [eq _ k.2.1, eq _ s]

theorem costs_rule (p : Priced w H) (n : ℕ) (A : Clade) (cap : A.card ≤ n)
    (sub : A ⊆ X) (h : A.Nonempty) :
    let F := costs w H (states X H) n
    F A ∈ offers w H (states X H) F A ∧ ∀ v ∈ offers w H (states X H) F A, F A ≤ v := by
  induction n with
  | zero =>
    have := card_pos.mpr h
    omega
  | succ n ih =>
    dsimp only
    let V := states X H
    have eq : offers w H V (costs w H V (n+1)) A = offers w H V (costs w H V n) A := by
      apply offer_congr _ p
      intro B b
      have := card_lt_card b
      simp only [costs, show B.card ≠ n+1 by omega, ↓reduceIte]
    rw [eq, costs]
    dsimp only
    split
    · have ne := has_offer p (costs w H V n) sub h
      rw [minimum, dite_eq_left ne]
      exact ⟨min'_mem _ _, fun _ hv => min'_le _ _ hv⟩
    · exact ih (by omega)

/-- `lem:table` The tabulation realizes the offer recurrence. -/
theorem costs_exact (p : Priced w H) (X : Clade) :
    ExactTable w X H (states X H) (costs w H (states X H) X.card) := by
  exact fun A _ h sub => costs_rule p _ _ (card_le_card sub) sub h

end TripletMax
