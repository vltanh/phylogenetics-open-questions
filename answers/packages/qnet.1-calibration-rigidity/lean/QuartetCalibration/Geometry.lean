module

public import QuartetCalibration.Defs

@[expose] public section

open scoped NNReal

namespace QuartetCalibration

theorem displays_corner_iff {n : ℕ} (s t : Split n) :
    displays t (corner s) ↔ t = s := by
  have hs := s.property
  have ht := t.property
  have hsa := s.val.1.isLt
  have hsb := s.val.2.isLt
  have hta := t.val.1.isLt
  have htb := t.val.2.isLt
  by_cases h : s.val.2.val + 1 < n
  · constructor
    · intro hd
      simp [corner, mkQuartet, displays, inside, h] at hd
      apply Subtype.ext
      apply Prod.ext <;> apply Fin.ext <;> omega
    · rintro rfl
      simp [corner, mkQuartet, displays, inside, h] ; omega
  · constructor
    · intro hd
      simp [corner, mkQuartet, displays, inside, h] at hd
      apply Subtype.ext
      apply Prod.ext <;> apply Fin.ext <;> omega
    · rintro rfl
      simp [corner, mkQuartet, displays, inside, h] ; omega

theorem support_corner {n : ℕ} (s : Split n) : support (corner s) = {s} := by
  ext t
  simp [support, displays_corner_iff]

theorem profile_corner {n : ℕ} (w : Split n → ℝ≥0) (s : Split n) :
    profile w (corner s) = w s := by
  simp [profile, support_corner]

theorem profile_spike {n : ℕ} (s : Split n) (x : ℝ≥0) (q : Quartet n) :
    profile (spike s x) q = if displays s q then x else 0 := by
  classical
  simp [profile, spike, support]

theorem profile_add {n : ℕ} (u v : Split n → ℝ≥0) (q : Quartet n) :
    profile (fun s => u s + v s) q = profile u q + profile v q := by
  simp [profile, Finset.sum_add_distrib]

theorem profile_mul {n : ℕ} (c : ℝ≥0) (w : Split n → ℝ≥0) (q : Quartet n) :
    profile (fun s => c * w s) q = c * profile w q := by
  simp [profile, Finset.mul_sum]

theorem profile_zero_of_inactive {n : ℕ} (q : Quartet n)
    (h : ¬∃ s : Split n, displays s q) (w : Split n → ℝ≥0) :
    profile w q = 0 := by
  have hs : support q = ∅ := by
    ext s
    simp only [support, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false]
    exact fun hd => h ⟨s, hd⟩
  simp [profile, hs]

theorem overlap_base {n : ℕ} (hn : 5 ≤ n) (s : Split n)
    (ha2 : s.val.1.val ≠ 2) :
    ∃ q : Quartet n, displays s q ∧ displays (baseSplit hn) q := by
  have hs := s.property
  have ha := s.val.1.isLt
  have hb := s.val.2.isLt
  by_cases h1 : s.val.1.val = 1
  · let q := mkQuartet (n := n) 1 2 0 (s.val.2.val + 1)
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    refine ⟨q, ?_, ?_⟩ <;>
      simp [q, mkQuartet, displays, inside, baseSplit, mkSplit] <;> omega
  · let q := mkQuartet (n := n) 1 2 s.val.1.val s.val.2.val
      (by omega) (by omega) ha hb
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    refine ⟨q, ?_, ?_⟩ <;>
      simp [q, mkQuartet, displays, inside, baseSplit, mkSplit] <;> omega

/-- Every circular split connects to [1,2] by at most two actual quartet overlaps. -/
theorem overlap_to_base {n : ℕ} (hn : 5 ≤ n) (s : Split n) :
    (∃ q : Quartet n, displays s q ∧ displays (baseSplit hn) q) ∨
    ∃ (t : Split n) (q r : Quartet n),
      displays s q ∧ displays t q ∧ displays t r ∧ displays (baseSplit hn) r := by
  by_cases ha2 : s.val.1.val = 2
  · have hs := s.property
    have ha := s.val.1.isLt
    have hb := s.val.2.isLt
    by_cases hlast : s.val.2.val + 1 < n
    · let q := mkQuartet (n := n) 2 s.val.2.val 0 (n - 1)
        (by omega) hb (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      obtain ⟨r, hr, hbase⟩ := overlap_base hn (wrapSplit hn) (by simp [wrapSplit, mkSplit])
      refine Or.inr ⟨wrapSplit hn, q, r, ?_, ?_, hr, hbase⟩ <;>
        simp [q, mkQuartet, displays, inside, wrapSplit, mkSplit] <;> omega
    · let q := mkQuartet (n := n) 3 4 0 1
        (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      obtain ⟨r, hr, hbase⟩ := overlap_base hn (farSplit hn) (by simp [farSplit, mkSplit])
      refine Or.inr ⟨farSplit hn, q, r, ?_, ?_, hr, hbase⟩ <;>
        simp [q, mkQuartet, displays, inside, farSplit, mkSplit] ; omega
  · exact Or.inl (overlap_base hn s ha2)

theorem base_ne_wrap {n : ℕ} (hn : 5 ≤ n) : baseSplit hn ≠ wrapSplit hn := by
  intro h
  have he := congrArg (fun s : Split n => s.val.2.val) h
  simp [baseSplit, wrapSplit, mkSplit] at he
  omega

theorem shared_displays {n : ℕ} (hn : 5 ≤ n) :
    displays (baseSplit hn) (sharedQuartet hn) ∧
    displays (wrapSplit hn) (sharedQuartet hn) := by
  simp [baseSplit, wrapSplit, sharedQuartet, mkSplit, mkQuartet, displays, inside] ; omega

theorem four_support_sparse : ∀ q : Quartet 4, (support q).card ≤ 1 := by decide

end QuartetCalibration
