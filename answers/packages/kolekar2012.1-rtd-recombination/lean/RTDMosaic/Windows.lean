import RTDMosaic.Defs

namespace RTDMosaic

theorem train_nil (L : ℕ) : train L [] = List.replicate L Base.C := by
  simp [train]

theorem train_cons (L a : ℕ) (as : List ℕ) :
    train L (a :: as) = List.replicate L Base.C ++
      (List.replicate a Base.A ++ train L as) := by
  simp [train, List.append_assoc]

theorem prefix_iff_take (w s : DNA) :
    «prefix» w s = true ↔ s.take w.length = w := by
  induction w generalizing s with
  | nil => simp [«prefix»]
  | cons a w ih =>
      cases s with
      | nil => simp [«prefix»]
      | cons b s => simp [«prefix», ih, eq_comm (a := a) (b := b)]

theorem mem_starts_iff_window (s w : DNA) (p : ℕ) (hw : w ≠ []) :
    p ∈ literalStarts s w ↔ window s p w.length = w := by
  simp only [literalStarts, List.mem_filter, List.mem_range, prefix_iff_take]
  constructor
  · exact fun h => h.2
  · intro h
    have hp : p < s.length := by
      have hh := congrArg List.length h
      have hwlen : 0 < w.length := List.length_pos_iff.mpr hw
      simp only [window, List.length_take, List.length_drop] at hh
      omega
    exact ⟨hp, h⟩

theorem window_prefix_C (L k : ℕ) (as : List ℕ) (hk : k ≤ L) :
    window (train L as) 0 k = List.replicate k Base.C := by
  simp [window, train, List.take_append, List.take_replicate,
    Nat.min_eq_left hk, Nat.sub_eq_zero_of_le hk]

/-- Every short literal window in a long-run train lies in one run, crosses one
    boundary, or lies wholly in the remaining train. This is the sequence-level
    bridge; it is proved from `take` and `drop`, before any histogram is defined. -/
theorem window_train_cons (L a p k : ℕ) (as : List ℕ)
    (hL : k ≤ L) (ha : k ≤ a) :
    window (train L (a :: as)) p k =
      if p + k ≤ L then List.replicate k Base.C
      else if p < L then
        List.replicate (L-p) Base.C ++ List.replicate (k-(L-p)) Base.A
      else if p + k ≤ L+a then List.replicate k Base.A
      else if p < L+a then
        List.replicate (L+a-p) Base.A ++ List.replicate (k-(L+a-p)) Base.C
      else window (train L as) (p-(L+a)) k := by
  by_cases h₁ : p+k ≤ L
  · have h₂ : p-L = 0 := by omega
    have h₃ : min k (L-p) = k := by omega
    have h₄ : k-(L-p) = 0 := by omega
    simp [h₁, window, train_cons, List.drop_append, List.take_append,
      List.drop_replicate, List.take_replicate, h₂, h₃, h₄]
  · by_cases h₂ : p < L
    · have h₃ : p-L = 0 := by omega
      have h₄ : min k (L-p) = L-p := by omega
      have h₅ : min (k-(L-p)) a = k-(L-p) := by omega
      have h₆ : k-(L-p)-a = 0 := by omega
      simp [h₁, h₂, window, train_cons, List.drop_append, List.take_append,
        List.drop_replicate, List.take_replicate, h₃, h₄, h₅, h₆]
    · by_cases h₃ : p+k ≤ L+a
      · have h₄ : L-p = 0 := by omega
        have h₅ : min k (a-(p-L)) = k := by omega
        have h₆ : k-(a-(p-L)) = 0 := by omega
        simp [h₁, h₂, h₃, window, train_cons, List.drop_append, List.take_append,
          List.drop_replicate, List.take_replicate, h₄, h₅, h₆]
      · by_cases h₄ : p < L+a
        · have h₅ : L-p = 0 := by omega
          have h₆ : a-(p-L) = L+a-p := by omega
          have h₇ : p-L-a = 0 := by omega
          have h₈ : min k (L+a-p) = L+a-p := by omega
          have h₉ : k-(L+a-p) ≤ L := by omega
          simp only [h₁, h₂, h₃, h₄, if_false, if_true]
          rw [window, train_cons, List.drop_append, List.drop_append]
          simp only [List.length_replicate, List.drop_replicate, h₅, h₆, h₇,
            List.replicate_zero, List.nil_append, List.drop_zero]
          rw [List.take_append]
          simp only [List.length_replicate, List.take_replicate, h₈]
          exact congrArg (List.append (List.replicate (L+a-p) Base.A))
            (window_prefix_C L (k-(L+a-p)) as h₉)
        · have h₅ : L-p = 0 := by omega
          have h₆ : a-(p-L) = 0 := by omega
          have h₇ : p-L-a = p-(L+a) := by omega
          simp [h₁, h₂, h₃, h₄, window, train_cons, List.drop_append,
            List.drop_replicate, h₅, h₆, h₇]

theorem window_train_simple (L k p : ℕ) (as : List ℕ)
    (hL : k ≤ L) (ha : ∀ a ∈ as, k ≤ a) :
    simpleWord (window (train L as) p k) := by
  revert ha
  induction as generalizing p with
  | nil =>
      intro ha
      refine ⟨min k (L-p), 0, Or.inr ?_⟩
      simp [window, train_nil, List.take_replicate, List.drop_replicate]
  | cons a as ih =>
      intro ha
      rw [window_train_cons L a p k as hL (ha a (by simp))]
      split_ifs with h₁ h₂ h₃ h₄
      · exact ⟨k,0,Or.inr (by simp)⟩
      · exact ⟨L-p,k-(L-p),Or.inr rfl⟩
      · exact ⟨k,0,Or.inl (by simp)⟩
      · exact ⟨L+a-p,k-(L+a-p),Or.inl rfl⟩
      · exact ih (p-(L+a)) (fun x hx => ha x (by simp [hx]))

theorem window_skip_head (L a p k : ℕ) (as : List ℕ)
    (hL : k ≤ L) (ha : k ≤ a) (hp : L+a ≤ p) :
    window (train L (a::as)) p k = window (train L as) (p-(L+a)) k := by
  by_cases hk : k = 0
  · simp [window, hk]
  rw [window_train_cons L a p k as hL ha]
  split_ifs <;> simp_all <;> omega

theorem window_inside_a (L a p k : ℕ) (as : List ℕ)
    (hL : k ≤ L) (ha : k ≤ a) (hp : L ≤ p) (he : p+k ≤ L+a) :
    window (train L (a::as)) p k = List.replicate k Base.A := by
  by_cases hk : k=0
  · subst k; simp [window]
  by_cases hk : k = 0
  · simp [window, hk]
  rw [window_train_cons L a p k as hL ha]
  split_ifs <;> simp_all <;> omega

theorem nonsimple_has_no_literal_occurrence (L : ℕ) (as : List ℕ) (w : DNA)
    (hw : w ≠ []) (hL : w.length ≤ L)
    (ha : ∀ a ∈ as, w.length ≤ a) (hnot : ¬simpleWord w) :
    literalStarts (train L as) w = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro p hp
  have he := (mem_starts_iff_window _ _ _ hw).mp hp
  exact hnot (he ▸ window_train_simple L w.length p as hL ha)

end RTDMosaic
