import RFEnvelopes.Defs
namespace RFEnvelopes.Tree
variable {α : Type*} [DecidableEq α]

theorem size_pos (t : Tree α) : 0 < t.size := by
  induction t with
  | leaf => simp [size]
  | fork l r hl hr => simp only [size]; omega

theorem labels_nonempty (t : Tree α) : t.labels.Nonempty := by
  induction t with
  | leaf a => exact ⟨a, by simp [labels]⟩
  | fork l r hl _ => exact hl.mono Finset.subset_union_left

theorem card_labels (t : Tree α) (h : t.Good) : t.labels.card = t.size := by
  induction t with
  | leaf => simp [labels, size]
  | fork l r hl hr =>
      rcases h with ⟨gl, gr, hd⟩
      simp only [labels, size, Finset.card_union_of_disjoint hd, hl gl, hr gr]

theorem size_one_iff (t : Tree α) : t.size = 1 ↔ t.internal = false := by
  cases t with
  | leaf => simp [size, internal]
  | fork l r =>
      have := size_pos l
      have := size_pos r
      simp only [size, internal, Bool.true_eq_false, iff_false]
      omega

theorem size_ge_two (l r : Tree α) : 2 ≤ (fork l r).size := by
  have := size_pos l
  have := size_pos r
  simp only [size]
  omega

theorem disjoint_not_mem {A B : Finset α} (h : Disjoint A B) {x : α}
    (hx : x ∈ A) : x ∉ B := by
  exact fun hy => (Finset.disjoint_left.mp h) hx hy

theorem rootDepth_self (s : Tree α) (h : s.Good) : s.rootDepth s.labels = 0 := by
  cases s with
  | leaf a => rfl
  | fork l r =>
      rcases h with ⟨_, _, hd⟩
      obtain ⟨a, ha⟩ := labels_nonempty l
      obtain ⟨b, hb⟩ := labels_nonempty r
      have hnL : ¬ l.labels ∪ r.labels ⊆ l.labels := by
        intro hh
        exact disjoint_not_mem hd (hh (Finset.mem_union_right _ hb)) hb
      have hnR : ¬ l.labels ∪ r.labels ⊆ r.labels := by
        intro hh
        exact disjoint_not_mem hd ha (hh (Finset.mem_union_left _ ha))
      simp [rootDepth, labels, hnL, hnR]

theorem leafSum_fork (s l r : Tree α) (h : Disjoint l.labels r.labels) :
    leafSum s (fork l r) = leafSum s l + leafSum s r := by
  simp only [leafSum, labels, Finset.sum_union h]

theorem leafSum_self (s : Tree α) (h : s.Good) : leafSum s s = s.sackin := by
  induction s with
  | leaf a => simp [leafSum, labels, rootDepth, sackin]
  | fork l r il ir =>
      rcases h with ⟨gl, gr, hd⟩
      have hL : leafSum (fork l r) l = (l.size : ℤ) + leafSum l l := by
        unfold leafSum
        have hx : ∀ a ∈ l.labels,
            (rootDepth (fork l r) {a} : ℤ) = 1 + (rootDepth l {a} : ℤ) := by
          intro a ha
          simp [rootDepth, Finset.singleton_subset_iff, ha]
        rw [Finset.sum_congr rfl hx]
        simp [Finset.sum_add_distrib, card_labels l gl]
      have hR : leafSum (fork l r) r = (r.size : ℤ) + leafSum r r := by
        unfold leafSum
        have hx : ∀ a ∈ r.labels,
            (rootDepth (fork l r) {a} : ℤ) = 1 + (rootDepth r {a} : ℤ) := by
          intro a ha
          have hn : a ∉ l.labels := disjoint_not_mem hd.symm ha
          simp [rootDepth, Finset.singleton_subset_iff, ha, hn]
        rw [Finset.sum_congr rfl hx]
        simp [Finset.sum_add_distrib, card_labels r gr]
      rw [leafSum_fork _ _ _ hd, hL, hR, il gl, ir gr]
      simp only [sackin, Nat.cast_add]
      ring

theorem rootDepth_mono (s : Tree α) (hs : s.Good) (A B : Finset α)
    (hne : A.Nonempty) (hab : A ⊆ B) (hbs : B ⊆ s.labels) :
    s.rootDepth B ≤ s.rootDepth A := by
  induction s with
  | leaf => simp [rootDepth]
  | fork l r il ir =>
      rcases hs with ⟨gl, gr, hd⟩
      by_cases hL : B ⊆ l.labels
      · have hAL := hab.trans hL
        simp only [rootDepth, if_pos hL, if_pos hAL]
        exact Nat.add_le_add_left (il gl hL) 1
      · by_cases hR : B ⊆ r.labels
        · have hAR := hab.trans hR
          have hnAL : ¬ A ⊆ l.labels := by
            intro hAL
            obtain ⟨a, ha⟩ := hne
            exact disjoint_not_mem hd (hAL ha) (hAR ha)
          simp only [rootDepth, if_neg hL, if_neg hnAL, if_pos hR, if_pos hAR]
          exact Nat.add_le_add_left (ir gr hR) 1
        · simp [rootDepth, hL, hR]

theorem leaf_depth_strict (s : Tree α) (hs : s.Good) (A : Finset α)
    (hA : A ⊆ s.labels) {x y : α} (hx : x ∈ A) (hy : y ∈ A) (hne : y ≠ x) :
    s.rootDepth A < s.rootDepth {x} := by
  induction s with
  | leaf a =>
      have hxa : x = a := by simpa [labels] using hA hx
      have hya : y = a := by simpa [labels] using hA hy
      exact False.elim (hne (hya.trans hxa.symm))
  | fork l r il ir =>
      rcases hs with ⟨gl, gr, hd⟩
      by_cases hL : A ⊆ l.labels
      · have hxl := hL hx
        simp only [rootDepth, if_pos hL, Finset.singleton_subset_iff, if_pos hxl]
        exact Nat.add_lt_add_left (il gl hL) 1
      · by_cases hR : A ⊆ r.labels
        · have hxr := hR hx
          have hnxl := disjoint_not_mem hd.symm hxr
          simp only [rootDepth, if_neg hL, if_pos hR, Finset.singleton_subset_iff,
            if_neg hnxl, if_pos hxr]
          exact Nat.add_lt_add_left (ir gr hR) 1
        · have hxU : x ∈ l.labels ∨ x ∈ r.labels := by
            simpa only [labels, Finset.mem_union] using hA hx
          rcases hxU with hxl | hxr
          · simp [rootDepth, hL, hR, Finset.singleton_subset_iff, hxl]
          · by_cases hxl : x ∈ l.labels
            · simp [rootDepth, hL, hR, Finset.singleton_subset_iff, hxl]
            · simp [rootDepth, hL, hR, Finset.singleton_subset_iff, hxl, hxr]

theorem leaf_child_left_ne (s r : Tree α) (hs : s.Good) {x : α}
    (hd : Disjoint ({x} : Finset α) r.labels) (hsub : {x} ∪ r.labels ⊆ s.labels) :
    s.rootDepth {x} ≠ s.rootDepth ({x} ∪ r.labels) := by
  obtain ⟨y, hy⟩ := labels_nonempty r
  have hne : y ≠ x := by
    intro he
    subst y
    exact disjoint_not_mem hd (by simp) hy
  exact Nat.ne_of_gt (leaf_depth_strict s hs _ hsub (by simp) (by simp [hy]) hne)

theorem leaf_child_right_ne (s l : Tree α) (hs : s.Good) {x : α}
    (hd : Disjoint l.labels ({x} : Finset α)) (hsub : l.labels ∪ {x} ⊆ s.labels) :
    s.rootDepth {x} ≠ s.rootDepth (l.labels ∪ {x}) := by
  simpa only [Finset.union_comm] using
    leaf_child_left_ne s l hs hd.symm (by simpa only [Finset.union_comm] using hsub)

theorem depthSum_nonneg (s g : Tree α) : 0 ≤ depthSum s g := by
  induction g with
  | leaf => simp [depthSum]
  | fork l r il ir =>
      simp only [depthSum]
      positivity

theorem depthSum_zero_iff (s g : Tree α) : depthSum s g = 0 ↔ RootSpanning s g := by
  induction g with
  | leaf => simp [depthSum, RootSpanning]
  | fork l r il ir =>
      have hl := depthSum_nonneg s l
      have hr := depthSum_nonneg s r
      have hd : (0 : ℤ) ≤ s.rootDepth (l.labels ∪ r.labels) := by positivity
      simp only [depthSum, RootSpanning, ← il, ← ir]
      constructor
      · intro h
        have hz : (s.rootDepth (l.labels ∪ r.labels) : ℤ) = 0 := by omega
        exact ⟨by exact_mod_cast hz, by omega, by omega⟩
      · rintro ⟨h, hl', hr'⟩
        simp [h, hl', hr']

/-- Classical Sackin bound, re-proved on the concrete tree datatype. -/
theorem sackin_bound (s : Tree α) :
    2 * (s.sackin : ℤ) ≤ (s.size : ℤ)^2 + s.size - 2 := by
  induction s with
  | leaf => norm_num [sackin, size]
  | fork l r il ir =>
      have hl : (1 : ℤ) ≤ l.size := by have h := size_pos l; omega
      have hr : (1 : ℤ) ≤ r.size := by have h := size_pos r; omega
      have hp := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)
      simp only [sackin, size, Nat.cast_add]
      nlinarith

theorem sackin_eq_iff (s : Tree α) :
    2 * (s.sackin : ℤ) = (s.size : ℤ)^2 + s.size - 2 ↔ s.Caterpillar := by
  induction s with
  | leaf => norm_num [sackin, size, Caterpillar]
  | fork l r il ir =>
      have bl := sackin_bound l
      have br := sackin_bound r
      have pl : (1 : ℤ) ≤ l.size := by have h := size_pos l; omega
      have pr : (1 : ℤ) ≤ r.size := by have h := size_pos r; omega
      have hp := mul_nonneg (sub_nonneg.mpr pl) (sub_nonneg.mpr pr)
      simp only [sackin, size, Nat.cast_add, Caterpillar]
      constructor
      · intro h
        have el : 2 * (l.sackin : ℤ) = (l.size : ℤ)^2 + l.size - 2 := by nlinarith
        have er : 2 * (r.sackin : ℤ) = (r.size : ℤ)^2 + r.size - 2 := by nlinarith
        have hz : ((l.size : ℤ)-1) * ((r.size : ℤ)-1) = 0 := by nlinarith
        refine ⟨il.mp el, ir.mp er, ?_⟩
        rcases mul_eq_zero.mp hz with hL | hR
        · left
          apply (size_one_iff l).mp
          have : (l.size : ℤ) = 1 := by omega
          exact_mod_cast this
        · right
          apply (size_one_iff r).mp
          have : (r.size : ℤ) = 1 := by omega
          exact_mod_cast this
      · rintro ⟨cl, cr, hsmall⟩
        have el := il.mpr cl
        have er := ir.mpr cr
        rcases hsmall with hL | hR
        · have he := (size_one_iff l).mpr hL
          simp only [he, Nat.cast_one] at *
          nlinarith
        · have he := (size_one_iff r).mpr hR
          simp only [he, Nat.cast_one] at *
          nlinarith
end RFEnvelopes.Tree
