import IndelACS.Edit

namespace IndelACS

noncomputable section

variable {α : Type*} [DecidableEq α] {x y : List α}

theorem prefix_length_le {s t : List α} (h : PrefixOf s t) : s.length ≤ t.length := by
  obtain ⟨q, rfl⟩ := h
  simp

theorem suffix_length_le {s t : List α} (h : SuffixOf s t) : s.length ≤ t.length := by
  obtain ⟨p, rfl⟩ := h
  simp

theorem maximum_mem (s : Finset ℕ) (hzero : 0 ∈ s) : s.sup id ∈ s := by
  obtain ⟨v, hv, heq⟩ := Finset.sup_mem_of_nonempty (f := id) ⟨0, hzero⟩
  exact heq ▸ hv

theorem left_zero (a : Anchor x y) (e : ℕ) : LeftReach a e 0 := by
  exact ⟨[], [], ⟨a.beforeX, by simp⟩, ⟨a.beforeY, by simp⟩, rfl,
    edit_mono (edit_refl []) (Nat.zero_le _)⟩

theorem right_zero (a : Anchor x y) (e : ℕ) : RightReach a e 0 := by
  exact ⟨[], [], ⟨a.afterX, by simp⟩, ⟨a.afterY, by simp⟩, rfl,
    edit_mono (edit_refl []) (Nat.zero_le _)⟩

theorem leftExtent_spec (a : Anchor x y) (e : ℕ) :
    LeftReach a e (leftExtent a e) ∧ leftExtent a e ≤ a.beforeX.length := by
  classical
  have hz : 0 ∈ leftLengths a e := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), left_zero a e⟩
  have hm := maximum_mem (leftLengths a e) hz
  obtain ⟨hr, he⟩ := Finset.mem_filter.mp hm
  exact ⟨he, Nat.le_of_lt_succ (Finset.mem_range.mp hr)⟩

theorem rightExtent_spec (a : Anchor x y) (e : ℕ) :
    RightReach a e (rightExtent a e) ∧ rightExtent a e ≤ a.afterX.length := by
  classical
  have hz : 0 ∈ rightLengths a e := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), right_zero a e⟩
  have hm := maximum_mem (rightLengths a e) hz
  obtain ⟨hr, he⟩ := Finset.mem_filter.mp hm
  exact ⟨he, Nat.le_of_lt_succ (Finset.mem_range.mp hr)⟩

theorem leftReach_le {a : Anchor x y} {e u : ℕ} (h : LeftReach a e u) :
    u ≤ leftExtent a e := by
  classical
  obtain ⟨sx, sy, hx, hy, hlen, he⟩ := h
  have hb := suffix_length_le hx
  have hm : u ∈ leftLengths a e := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), ⟨sx, sy, hx, hy, hlen, he⟩⟩
  exact Finset.le_sup (f := id) hm

theorem rightReach_le {a : Anchor x y} {e u : ℕ} (h : RightReach a e u) :
    u ≤ rightExtent a e := by
  classical
  obtain ⟨sx, sy, hx, hy, hlen, he⟩ := h
  have hb := prefix_length_le hx
  have hm : u ∈ rightLengths a e := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), ⟨sx, sy, hx, hy, hlen, he⟩⟩
  exact Finset.le_sup (f := id) hm

/-- Each one of the k+1 candidates concatenates real edit transcripts. -/
theorem candidate_anchored (a : Anchor x y) {k e : ℕ} (he : e ≤ k) :
    AnchoredInterval a k (candidateLeft a e) (candidateRight a k e) := by
  obtain ⟨hl, hleftbound⟩ := leftExtent_spec a e
  obtain ⟨hr, hrightbound⟩ := rightExtent_spec a (k - e)
  obtain ⟨sx, sy, hsx, hsy, hsl, hsel⟩ := hl
  obtain ⟨tx, ty, htx, hty, htl, htel⟩ := hr
  refine ⟨e, k - e, sx, sy, tx, ty, by omega,
    hsx, hsy, htx, hty, hsel, htel, ?_, ?_⟩
  · unfold candidateLeft
    rw [hsl]
    exact Nat.sub_add_cancel hleftbound
  · simp [candidateRight, htl]

/-- The anchor model is connected to literal substrings of both input lists. -/
theorem anchored_realizable {a : Anchor x y} {k first last : ℕ}
    (h : AnchoredInterval a k first last) : Realizable x y k first last := by
  obtain ⟨e, f, sx, sy, tx, ty, hef, hsx, hsy, htx, hty,
    hleft, hright, hfirst, hlast⟩ := h
  obtain ⟨px, hpx⟩ := hsx
  obtain ⟨py, hpy⟩ := hsy
  obtain ⟨qx, hqx⟩ := htx
  obtain ⟨qy, hqy⟩ := hty
  have hpxlen : px.length = first := by
    have := congrArg List.length hpx
    simp only [List.length_append] at this
    omega
  have hmiddle : EditWithin e (sx ++ a.word) (sy ++ a.word) := by
    simpa using edit_append hleft (edit_refl a.word)
  refine ⟨sx ++ a.word ++ tx, sy ++ a.word ++ ty,
    ⟨px, qx, ?_, hpxlen, ?_⟩, ⟨py, qy, ?_⟩,
    edit_mono (edit_append hmiddle hright) hef⟩
  · refine a.source_eq.trans ?_
    rw [hpx, hqx]
    simp [List.append_assoc]
  · simp only [List.length_append]
    omega
  · refine a.target_eq.trans ?_
    rw [hpy, hqy]
    simp [List.append_assoc]

theorem anchored_bounds {a : Anchor x y} {k first last : ℕ}
    (h : AnchoredInterval a k first last) : first ≤ last ∧ last ≤ x.length := by
  obtain ⟨sx, sy, ⟨px, qx, hx, hpx, hlast⟩, hy, he⟩ := anchored_realizable h
  have hlen := congrArg List.length hx
  simp only [List.length_append] at hlen
  omega

/-- All target lengths are optimized independently on the two sides. The
actual left edit cost selects a dominating candidate, with no equal-length
or fixed-diagonal assumption. -/
theorem anchored_dominated {a : Anchor x y} {k first last : ℕ}
    (h : AnchoredInterval a k first last) :
    ∃ e ≤ k, candidateLeft a e ≤ first ∧ last ≤ candidateRight a k e := by
  obtain ⟨e, f, sx, sy, tx, ty, hef, hsx, hsy, htx, hty,
    hleft, hright, hfirst, hlast⟩ := h
  have hl := leftReach_le (a := a) (e := e) (u := sx.length)
    ⟨sx, sy, hsx, hsy, rfl, hleft⟩
  have hr := rightReach_le (a := a) (e := k - e) (u := tx.length)
    ⟨tx, ty, htx, hty, rfl, edit_mono hright (by omega)⟩
  have hb := (leftExtent_spec a e).2
  refine ⟨e, by omega, ?_, ?_⟩
  · unfold candidateLeft
    omega
  · unfold candidateRight
    omega

/-- Exact equality of the whole source-interval closure and k+1 candidates. -/
theorem coverage_compression (a : Anchor x y) (k i j : ℕ) :
    Covered a k i j ↔ i ≤ j ∧
      ∃ e ≤ k, candidateLeft a e ≤ i ∧ j ≤ candidateRight a k e := by
  constructor
  · rintro ⟨hij, first, last, ha, hli, hjr⟩
    obtain ⟨e, he, hl, hr⟩ := anchored_dominated ha
    exact ⟨hij, e, he, hl.trans hli, hjr.trans hr⟩
  · rintro ⟨hij, e, he, hl, hr⟩
    exact ⟨hij, candidateLeft a e, candidateRight a k e,
      candidate_anchored a he, hl, hr⟩

theorem covered_realizable {a : Anchor x y} {k i j : ℕ}
    (h : Covered a k i j) : Realizable x y k i j := by
  obtain ⟨hij, first, last, ha, hli, hjr⟩ := h
  exact realizable_restrict (anchored_realizable ha) hli hij hjr

theorem exactProfile_eq_compressed (a : Anchor x y) (k i : ℕ) :
    exactProfile a k i = compressedProfile a k i := by
  classical
  unfold exactProfile compressedProfile
  apply Nat.le_antisymm
  · apply Finset.sup_le
    intro length hlength
    have hc := (Finset.mem_filter.mp hlength).2
    obtain ⟨hij, e, he, hl, hr⟩ := (coverage_compression a k i (i + length)).mp hc
    have hvalue : length ≤ intervalValue (candidateLeft a e) (candidateRight a k e) i := by
      simp only [intervalValue, if_pos hl]
      omega
    exact Finset.le_sup_of_le (Finset.mem_range.mpr (by omega)) hvalue
  · apply Finset.sup_le
    intro e he
    have hek : e ≤ k := by have := Finset.mem_range.mp he; omega
    have hb := anchored_bounds (candidate_anchored a hek)
    by_cases hl : candidateLeft a e ≤ i
    · by_cases hr : i ≤ candidateRight a k e
      · have hc : Covered a k i (i + (candidateRight a k e - i)) := by
          apply (coverage_compression a k i _).mpr
          exact ⟨by omega, e, hek, hl, by omega⟩
        have hm : candidateRight a k e - i ∈
            (Finset.range (x.length + 1)).filter (fun length => Covered a k i (i + length)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hc⟩
        simpa only [intervalValue, if_pos hl, id_eq] using Finset.le_sup (f := id) hm
      · have hz : candidateRight a k e - i = 0 := by omega
        simp [intervalValue, hl, hz]
    · simp [intervalValue, hl]

theorem family_exactProfile_eq_compressed (anchors : Finset (Anchor x y)) (k i : ℕ) :
    familyExactProfile anchors k i = familyCompressedProfile anchors k i := by
  unfold familyExactProfile familyCompressedProfile
  apply Finset.sup_congr rfl
  intro a ha
  exact exactProfile_eq_compressed a k i

theorem exactProfile_length_bound (a : Anchor x y) (k i : ℕ) :
    exactProfile a k i ≤ y.length + k := by
  classical
  unfold exactProfile
  apply Finset.sup_le
  intro length hlength
  have hc := (Finset.mem_filter.mp hlength).2
  have hb := realizable_length_bound (covered_realizable hc)
  change length ≤ _
  omega

end

end IndelACS
