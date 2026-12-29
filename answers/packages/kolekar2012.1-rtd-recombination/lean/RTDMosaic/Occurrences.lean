import RTDMosaic.Windows

namespace RTDMosaic

@[simp] theorem mem_offset (d p : ℕ) (ps : List ℕ) :
    p ∈ offset d ps ↔ d ≤ p ∧ p-d ∈ ps := by
  simp only [offset, List.mem_map]
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨by omega, by simpa using hq⟩
  · rintro ⟨h,hp⟩
    exact ⟨p-d,hp,by omega⟩

@[simp] theorem mem_interval (b n p : ℕ) :
    p ∈ interval b n ↔ b ≤ p ∧ p < b+n := by
  simp only [interval, mem_offset, List.mem_range]
  omega

theorem offset_pairwise (d : ℕ) (ps : List ℕ)
    (h : ps.Pairwise (· < ·)) : (offset d ps).Pairwise (· < ·) := by
  rw [offset, List.pairwise_map]
  exact h.imp (by intros; omega)

theorem interval_pairwise (b n : ℕ) : (interval b n).Pairwise (· < ·) := by
  exact offset_pairwise b _ List.pairwise_lt_range

theorem literalStarts_pairwise (s w : DNA) :
    (literalStarts s w).Pairwise (· < ·) := by
  exact List.pairwise_lt_range.filter _

theorem append_offset_pairwise (b : ℕ) (xs ys : List ℕ)
    (hx : xs.Pairwise (· < ·)) (hy : ys.Pairwise (· < ·))
    (hb : ∀ x ∈ xs, x < b) : (xs ++ offset b ys).Pairwise (· < ·) := by
  rw [List.pairwise_append]
  refine ⟨hx, offset_pairwise b ys hy, ?_⟩
  intro x hx y hy
  have h₁ := hb x hx
  have h₂ := (mem_offset b y ys).mp hy
  omega

theorem ca_eq_a (x y k : ℕ) :
    List.replicate x Base.C ++ List.replicate y Base.A = List.replicate k Base.A ↔
      x=0 ∧ y=k := by
  constructor
  · intro h
    have hc := congrArg (List.count Base.C) h
    have ha := congrArg (List.count Base.A) h
    simpa [List.count_replicate] using And.intro hc ha
  · rintro ⟨rfl,rfl⟩; simp

theorem ac_eq_a (x y k : ℕ) :
    List.replicate x Base.A ++ List.replicate y Base.C = List.replicate k Base.A ↔
      x=k ∧ y=0 := by
  constructor
  · intro h
    have ha := congrArg (List.count Base.A) h
    have hc := congrArg (List.count Base.C) h
    simpa [List.count_replicate] using And.intro ha hc
  · rintro ⟨rfl,rfl⟩; simp

theorem ca_eq_c (x y k : ℕ) :
    List.replicate x Base.C ++ List.replicate y Base.A = List.replicate k Base.C ↔
      x=k ∧ y=0 := by
  constructor
  · intro h
    have hc := congrArg (List.count Base.C) h
    have ha := congrArg (List.count Base.A) h
    simpa [List.count_replicate] using And.intro hc ha
  · rintro ⟨rfl,rfl⟩; simp

theorem ac_eq_c (x y k : ℕ) :
    List.replicate x Base.A ++ List.replicate y Base.C = List.replicate k Base.C ↔
      x=0 ∧ y=k := by
  constructor
  · intro h
    have ha := congrArg (List.count Base.A) h
    have hc := congrArg (List.count Base.C) h
    simpa [List.count_replicate] using And.intro ha hc
  · rintro ⟨rfl,rfl⟩; simp

theorem ac_eq_ac (x y u v : ℕ) :
    List.replicate x Base.A ++ List.replicate y Base.C =
      List.replicate u Base.A ++ List.replicate v Base.C ↔ x=u ∧ y=v := by
  constructor
  · intro h
    have ha := congrArg (List.count Base.A) h
    have hc := congrArg (List.count Base.C) h
    simpa [List.count_replicate] using And.intro ha hc
  · rintro ⟨rfl,rfl⟩; rfl

theorem ca_eq_ca (x y u v : ℕ) :
    List.replicate x Base.C ++ List.replicate y Base.A =
      List.replicate u Base.C ++ List.replicate v Base.A ↔ x=u ∧ y=v := by
  constructor
  · intro h
    have hc := congrArg (List.count Base.C) h
    have ha := congrArg (List.count Base.A) h
    simpa [List.count_replicate] using And.intro hc ha
  · rintro ⟨rfl,rfl⟩; rfl

theorem ac_ne_ca (x y u v : ℕ) (hx : 0<x) (hu : 0<u) :
    List.replicate x Base.A ++ List.replicate y Base.C ≠
      List.replicate u Base.C ++ List.replicate v Base.A := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x≠0)
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u≠0)
  simp [List.replicate_succ]

theorem mono_a_ne_c (k : ℕ) (hk : 0<k) :
    List.replicate k Base.A ≠ List.replicate k Base.C := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  simp [List.replicate_succ]

theorem start_a_cons_iff (L a k p : ℕ) (as : List ℕ)
    (hk : 0<k) (hL : k ≤ L) (ha : k ≤ a) :
    p ∈ literalStarts (train L (a::as)) (List.replicate k Base.A) ↔
      (L ≤ p ∧ p+k ≤ L+a) ∨
        (L+a ≤ p ∧ p-(L+a) ∈ literalStarts (train L as) (List.replicate k Base.A)) := by
  rw [mem_starts_iff_window _ _ _ (by simpa using Nat.ne_of_gt hk)]
  simp only [List.length_replicate]
  rw [window_train_cons L a p k as hL ha]
  rw [mem_starts_iff_window _ _ _ (by simpa using Nat.ne_of_gt hk)]
  simp only [List.length_replicate]
  split_ifs with h₁ h₂ h₃ h₄
  · simp [Ne.symm (mono_a_ne_c k hk)]; omega
  · rw [ca_eq_a]; omega
  · simp; omega
  · rw [ac_eq_a]; omega
  · simp only [show L+a ≤ p by omega, show ¬ (L ≤ p ∧ p+k ≤ L+a) by omega, false_or, true_and]

theorem start_c_cons_iff (L a k p : ℕ) (as : List ℕ)
    (hk : 0<k) (hL : k ≤ L) (ha : k ≤ a) :
    p ∈ literalStarts (train L (a::as)) (List.replicate k Base.C) ↔
      p+k ≤ L ∨
        (L+a ≤ p ∧ p-(L+a) ∈ literalStarts (train L as) (List.replicate k Base.C)) := by
  rw [mem_starts_iff_window _ _ _ (by simpa using Nat.ne_of_gt hk)]
  simp only [List.length_replicate]
  rw [window_train_cons L a p k as hL ha]
  rw [mem_starts_iff_window _ _ _ (by simpa using Nat.ne_of_gt hk)]
  simp only [List.length_replicate]
  split_ifs with h₁ h₂ h₃ h₄
  · simp; omega
  · rw [ca_eq_c]; omega
  · simp [mono_a_ne_c k hk]; omega
  · rw [ac_eq_c]; omega
  · simp only [show L+a ≤ p by omega, show ¬ (p+k ≤ L) by omega, false_or, true_and]

theorem starts_a_cons (L a k : ℕ) (as : List ℕ)
    (hk : 0<k) (hL : k ≤ L) (ha : k ≤ a) :
    literalStarts (train L (a::as)) (List.replicate k Base.A) =
      interval L (a-k+1) ++ offset (L+a)
        (literalStarts (train L as) (List.replicate k Base.A)) := by
  apply (literalStarts_pairwise _ _).eq_of_mem_iff
    (append_offset_pairwise (L+a) _ _ (interval_pairwise _ _)
      (literalStarts_pairwise _ _) (by intro p hp; have := (mem_interval _ _ _).mp hp; omega))
  intro p
  rw [start_a_cons_iff L a k p as hk hL ha]
  simp only [List.mem_append, mem_interval, mem_offset]
  exact or_congr (by omega) Iff.rfl

theorem starts_c_cons (L a k : ℕ) (as : List ℕ)
    (hk : 0<k) (hL : k ≤ L) (ha : k ≤ a) :
    literalStarts (train L (a::as)) (List.replicate k Base.C) =
      interval 0 (L-k+1) ++ offset (L+a)
        (literalStarts (train L as) (List.replicate k Base.C)) := by
  apply (literalStarts_pairwise _ _).eq_of_mem_iff
    (append_offset_pairwise (L+a) _ _ (interval_pairwise _ _)
      (literalStarts_pairwise _ _) (by intro p hp; have := (mem_interval _ _ _).mp hp; omega))
  intro p
  rw [start_c_cons_iff L a k p as hk hL ha]
  simp only [List.mem_append, mem_interval, mem_offset]
  exact or_congr (by omega) Iff.rfl

theorem start_ca_cons_iff (L a u v p : ℕ) (as : List ℕ)
    (hu : 0<u) (hv : 0<v) (hL : u+v ≤ L) (ha : u+v ≤ a) :
    p ∈ literalStarts (train L (a::as))
        (List.replicate u Base.C ++ List.replicate v Base.A) ↔
      p=L-u ∨ (L+a ≤ p ∧ p-(L+a) ∈ literalStarts (train L as)
        (List.replicate u Base.C ++ List.replicate v Base.A)) := by
  have hw : List.replicate u Base.C ++ List.replicate v Base.A ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  rw [mem_starts_iff_window _ _ _ hw]
  simp only [List.length_append, List.length_replicate]
  rw [window_train_cons L a p (u+v) as hL ha]
  rw [mem_starts_iff_window _ _ _ hw]
  simp only [List.length_append, List.length_replicate]
  split_ifs with h₁ h₂ h₃ h₄
  · rw [eq_comm, ca_eq_c]; omega
  · rw [ca_eq_ca]; omega
  · rw [eq_comm, ca_eq_a]; omega
  · have hn := ac_ne_ca (L+a-p) ((u+v)-(L+a-p)) u v (by omega) hu
    simp only [hn, false_iff]; omega
  · simp only [show L+a ≤ p by omega, show ¬ p=L-u by omega, false_or, true_and]

theorem start_ac_cons_iff (L a u v p : ℕ) (as : List ℕ)
    (hu : 0<u) (hv : 0<v) (hL : u+v ≤ L) (ha : u+v ≤ a) :
    p ∈ literalStarts (train L (a::as))
        (List.replicate u Base.A ++ List.replicate v Base.C) ↔
      p=L+a-u ∨ (L+a ≤ p ∧ p-(L+a) ∈ literalStarts (train L as)
        (List.replicate u Base.A ++ List.replicate v Base.C)) := by
  have hw : List.replicate u Base.A ++ List.replicate v Base.C ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  rw [mem_starts_iff_window _ _ _ hw]
  simp only [List.length_append, List.length_replicate]
  rw [window_train_cons L a p (u+v) as hL ha]
  rw [mem_starts_iff_window _ _ _ hw]
  simp only [List.length_append, List.length_replicate]
  split_ifs with h₁ h₂ h₃ h₄
  · rw [eq_comm, ac_eq_c]; omega
  · have hn := ac_ne_ca u v (L-p) ((u+v)-(L-p)) hu (by omega)
    simp only [Ne.symm hn, false_iff]; omega
  · rw [eq_comm, ac_eq_a]; omega
  · rw [ac_eq_ac]; omega
  · simp only [show L+a ≤ p by omega, show ¬ p=L+a-u by omega, false_or, true_and]

theorem starts_ca_cons (L a u v : ℕ) (as : List ℕ)
    (hu : 0<u) (hv : 0<v) (hL : u+v ≤ L) (ha : u+v ≤ a) :
    literalStarts (train L (a::as))
        (List.replicate u Base.C ++ List.replicate v Base.A) =
      [L-u] ++ offset (L+a) (literalStarts (train L as)
        (List.replicate u Base.C ++ List.replicate v Base.A)) := by
  apply (literalStarts_pairwise _ _).eq_of_mem_iff
    (append_offset_pairwise (L+a) _ _ (by simp) (literalStarts_pairwise _ _)
      (by intro p hp; simp only [List.mem_singleton] at hp; omega))
  intro p
  rw [start_ca_cons_iff L a u v p as hu hv hL ha]
  simp [mem_offset]

theorem starts_ac_cons (L a u v : ℕ) (as : List ℕ)
    (hu : 0<u) (hv : 0<v) (hL : u+v ≤ L) (ha : u+v ≤ a) :
    literalStarts (train L (a::as))
        (List.replicate u Base.A ++ List.replicate v Base.C) =
      [L+a-u] ++ offset (L+a) (literalStarts (train L as)
        (List.replicate u Base.A ++ List.replicate v Base.C)) := by
  apply (literalStarts_pairwise _ _).eq_of_mem_iff
    (append_offset_pairwise (L+a) _ _ (by simp) (literalStarts_pairwise _ _)
      (by intro p hp; simp only [List.mem_singleton] at hp; omega))
  intro p
  rw [start_ac_cons_iff L a u v p as hu hv hL ha]
  simp [mem_offset]

theorem starts_a_nil (L k : ℕ) (hk : 0<k) :
    literalStarts (train L []) (List.replicate k Base.A) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro p hp
  rw [mem_starts_iff_window _ _ _ (by simpa using Nat.ne_of_gt hk)] at hp
  simp only [List.length_replicate, window, train_nil,
    List.drop_replicate, List.take_replicate] at hp
  have hcount := congrArg (List.count Base.A) hp
  simp [List.count_replicate] at hcount
  omega

theorem starts_c_nil (L k : ℕ) (hk : 0<k) (hL : k ≤ L) :
    literalStarts (train L []) (List.replicate k Base.C) = interval 0 (L-k+1) := by
  apply (literalStarts_pairwise _ _).eq_of_mem_iff (interval_pairwise _ _)
  intro p
  rw [mem_starts_iff_window _ _ _ (by simpa using Nat.ne_of_gt hk)]
  simp only [List.length_replicate, window, train_nil, List.drop_replicate,
    List.take_replicate, mem_interval]
  constructor
  · intro h; have := congrArg List.length h; simp at this; omega
  · intro h; have he : min k (L-p)=k := by omega
    rw [he]

theorem starts_ca_nil (L u v : ℕ) (hv : 0<v) :
    literalStarts (train L [])
      (List.replicate u Base.C ++ List.replicate v Base.A) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro p hp
  rw [mem_starts_iff_window _ _ _ (by simp; omega)] at hp
  simp only [List.length_append, List.length_replicate, window, train_nil,
    List.drop_replicate, List.take_replicate] at hp
  have hcount := congrArg (List.count Base.A) hp
  simp [List.count_replicate] at hcount; omega

theorem starts_ac_nil (L u v : ℕ) (hu : 0<u) :
    literalStarts (train L [])
      (List.replicate u Base.A ++ List.replicate v Base.C) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro p hp
  rw [mem_starts_iff_window _ _ _ (by simp; omega)] at hp
  simp only [List.length_append, List.length_replicate, window, train_nil,
    List.drop_replicate, List.take_replicate] at hp
  have hcount := congrArg (List.count Base.A) hp
  simp [List.count_replicate] at hcount; omega

end RTDMosaic
