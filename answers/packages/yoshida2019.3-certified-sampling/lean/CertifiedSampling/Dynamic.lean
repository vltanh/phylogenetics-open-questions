import CertifiedSampling.Intervals

namespace CertifiedSampling

variable {n : ℕ} {D : Finset ℝ} {w : ℝ → ℝ} {x : Fin n → ℝ}

theorem trace_valid {q : ℕ} {j : Fin n} {c : ℝ} (p : Trace D w x q j c) :
    1 ≤ q ∧ q ≤ j.val+1 := by
  induction p with
  | one j => omega
  | @snoc q i c p j hij ih =>
    have hlt : i.val < j.val := hij
    omega

/-- A path is an actual selected row set with exactly the stated cost. -/
theorem trace_selection (hx : StrictMono x) {q : ℕ} {j : Fin n} {c : ℝ}
    (p : Trace D w x q j c) :
    ∃ S : Finset ℝ, ∃ hS : S.Nonempty,
      S ⊆ Finset.univ.image x ∧ S.card = q ∧ hi S hS = x j ∧ prefixLoss D S hS w = c := by
  classical
  induction p with
  | one j =>
    refine ⟨{x j}, Finset.singleton_nonempty _, ?_, by simp,
      hi_singleton _, prefix_singleton D w _⟩
    intro t ht
    have heq : t = x j := Finset.mem_singleton.mp ht
    rw [heq]
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  | @snoc q i c p j hij ih =>
    rcases ih with ⟨S, hS, hsub, hcard, hhi, hcost⟩
    have hb : hi S hS < x j := by rw [hhi]; exact hx hij
    have hnot : x j ∉ S := by
      intro hj
      exact (not_lt_of_ge (le_hi hS hj)) hb
    refine ⟨insert (x j) S, Finset.insert_nonempty _ _, ?_, ?_,
      hi_insert_above hS hb, ?_⟩
    · intro t ht
      rcases Finset.mem_insert.mp ht with heq | ht
      · rw [heq]
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
      · exact hsub ht
    · rw [Finset.card_insert_of_notMem hnot, hcard]
    · rw [prefix_insert_right hS D w hb, hcost, hhi]

/-- Conversely every nonempty row subset has a path; no candidate is omitted. -/
theorem selection_trace (hx : StrictMono x) (S : Finset ℝ) (hS : S.Nonempty)
    (hsub : S ⊆ Finset.univ.image x) :
    ∃ j, hi S hS = x j ∧ Trace D w x S.card j (prefixLoss D S hS w) := by
  classical
  suffices h : ∀ q (S : Finset ℝ) (hS : S.Nonempty),
      S ⊆ Finset.univ.image x → S.card = q →
      ∃ j, hi S hS = x j ∧ Trace D w x q j (prefixLoss D S hS w) by
    exact h S.card S hS hsub rfl
  intro q
  induction q with
  | zero =>
    intro S hS hsub hcard
    have := Finset.card_pos.mpr hS
    omega
  | succ q ih =>
    intro S hS hsub hcard
    by_cases hq : q = 0
    · subst q
      rcases Finset.card_eq_one.mp hcard with ⟨s, heq⟩
      subst S
      rcases Finset.mem_image.mp (hsub (Finset.mem_singleton_self s)) with ⟨j, hj, hjs⟩
      refine ⟨j, ?_, ?_⟩
      · simpa [hi_singleton] using hjs.symm
      · simpa [prefix_singleton, hjs] using (Trace.one (D := D) (w := w) (x := x) j)
    · let b := hi S hS
      let T := S.erase b
      have hbmem : b ∈ S := hi_mem hS
      have hcardT : T.card = q := by
        dsimp [T]
        rw [Finset.card_erase_of_mem hbmem, hcard]
        omega
      have hT : T.Nonempty := Finset.card_pos.mp (by rw [hcardT]; omega)
      have hsubT : T ⊆ Finset.univ.image x := (Finset.erase_subset b S).trans hsub
      rcases ih T hT hsubT hcardT with ⟨i, hhiT, p⟩
      rcases Finset.mem_image.mp (hsub hbmem) with ⟨j, hj, hjs⟩
      have hmemT : hi T hT ∈ S.erase b := hi_mem hT
      have hle : hi T hT ≤ b := le_hi hS (Finset.mem_erase.mp hmemT).2
      have hne : hi T hT ≠ b := (Finset.mem_erase.mp hmemT).1
      have hless : hi T hT < b := by
        by_contra h
        exact hne (le_antisymm hle (le_of_not_gt h))
      have hij : i < j := by
        by_contra h
        have hji : j ≤ i := le_of_not_gt h
        have hmono := hx.monotone hji
        rw [hjs, ← hhiT] at hmono
        linarith
      have hset : insert b T = S := Finset.insert_erase hbmem
      have hcost : prefixLoss D S hS w =
          prefixLoss D T hT w + gapCost D w (x i) (x j) := by
        have hh := prefix_insert_right hT D w hless
        have he := congrArg (fun R : {U : Finset ℝ // U.Nonempty} =>
          prefixLoss D R.val R.property w)
          (Subtype.ext hset : (⟨insert b T, Finset.insert_nonempty b T⟩ :
            {U : Finset ℝ // U.Nonempty}) = ⟨S, hS⟩)
        exact he.symm.trans (by simpa only [hhiT, hjs] using hh)
      refine ⟨j, hjs.symm, ?_⟩
      rw [hcost]
      exact Trace.snoc p j hij

theorem bellman_lower {B : ℕ → Fin n → ℝ} (hB : BellmanCertificate D w x B)
    {q : ℕ} {j : Fin n} {c : ℝ} (p : Trace D w x q j c) : B q j ≤ c := by
  induction p with
  | one j => exact (hB.1 j).le
  | @snoc q i c p j hij ih =>
    have hv := trace_valid p
    exact (hB.2.1 q hv.1 i j hv.2 hij).trans (by simpa only [add_comm] using add_le_add_right ih (gapCost D w (x i) (x j)))

theorem bellman_attained {B : ℕ → Fin n → ℝ} (hB : BellmanCertificate D w x B)
    (q : ℕ) (hq : 1 ≤ q) (j : Fin n) (hj : q ≤ j.val+1) :
    Trace D w x q j (B q j) := by
  suffices h : ∀ q, 1 ≤ q → ∀ j : Fin n, q ≤ j.val+1 → Trace D w x q j (B q j) by
    exact h q hq j hj
  intro q
  induction q with
  | zero => intro hq; omega
  | succ q ih =>
    intro hq j hj
    by_cases hz : q = 0
    · subst q
      rw [hB.1 j]
      exact Trace.one j
    · have hq' : 1 ≤ q := by omega
      rcases hB.2.2 q hq' j hj with ⟨i, hi, hij, heq⟩
      rw [heq]
      exact Trace.snoc (ih hq' i hi) j hij

/-- The certificate proves the global minimum over every k-row subset, including attainment. -/
theorem certified_row_optimum (hx : StrictMono x) {B : ℕ → Fin n → ℝ}
    (hB : BellmanCertificate D w x B) (k : ℕ) (hk : 1 ≤ k) (v : ℝ)
    (hfinal : FinalMinimum D w x B k v) :
    (∃ S : Finset ℝ, ∃ hS : S.Nonempty,
      S ⊆ Finset.univ.image x ∧ S.card = k ∧ loss D S hS w = v) ∧
    (∀ S : Finset ℝ, ∀ hS : S.Nonempty,
      S ⊆ Finset.univ.image x → S.card = k → v ≤ loss D S hS w) := by
  constructor
  · rcases hfinal.2 with ⟨j, hj, heq⟩
    rcases trace_selection hx (bellman_attained hB k hk j hj) with
      ⟨S, hS, hsub, hcard, hhi, hcost⟩
    refine ⟨S, hS, hsub, hcard, ?_⟩
    unfold prefixLoss at hcost
    rw [hhi] at hcost
    linarith
  · intro S hS hsub hcard
    rcases selection_trace hx S hS hsub with ⟨j, hhi, p⟩
    rw [hcard] at p
    have hv := trace_valid p
    have hlo := bellman_lower hB p
    have hfin := hfinal.1 j hv.2
    unfold prefixLoss at hlo
    rw [hhi] at hlo
    linarith

end CertifiedSampling
