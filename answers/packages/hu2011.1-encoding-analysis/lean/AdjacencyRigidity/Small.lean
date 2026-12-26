import AdjacencyRigidity.Main

namespace AdjacencyRigidity

theorem matching_ext_iff {α : Type*} (M N : Matching α) :
    M = N ↔ ∀ x, M.mate x = N.mate x :=
  ⟨fun h x => congrArg (fun P : Matching α => P.mate x) h, Matching.ext⟩

/-- Exhaustive four-extremity classification, using the concrete involution laws. -/
theorem small_exhaust (M : Matching (Fin 4)) : ∃ i : Fin 3, M = small i := by
  have h₀ := M.involutive 0
  have h₁ := M.involutive 1
  have h₂ := M.involutive 2
  have h₃ := M.involutive 3
  have k₀ := M.noFixed 0
  have k₁ := M.noFixed 1
  have k₂ := M.noFixed 2
  have k₃ := M.noFixed 3
  have table : M = small 0 ∨ M = small 1 ∨ M = small 2 := by
    generalize e₀ : M.mate 0 = x₀ at *
    generalize e₁ : M.mate 1 = x₁ at *
    generalize e₂ : M.mate 2 = x₂ at *
    generalize e₃ : M.mate 3 = x₃ at *
    fin_cases x₀ <;> fin_cases x₁ <;> fin_cases x₂ <;> fin_cases x₃ <;>
      simp_all [matching_ext_iff, small, smallMate, Fin.forall_fin_succ]
  rcases table with h | h | h
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩
  · exact ⟨2, h⟩

theorem small_injective : Function.Injective small := by
  intro i j h
  have hm := congrArg (fun M : Matching (Fin 4) => M.mate 0) h
  fin_cases i <;> fin_cases j <;> simp_all [small, smallMate]

theorem small_end_ne (j : Fin 3) : (0 : Fin 4) ≠ smallEnd j := by
  fin_cases j <;> decide

theorem small_presence (i j : Fin 3) :
    (small i).mate 0 = smallEnd j ↔ i = j := by
  fin_cases i <;> fin_cases j <;> decide

theorem other_ne (j : Fin 3) : other j ≠ j := by
  fin_cases j <;> decide

theorem small_force (i j : Fin 3) : force (small i) 0 (smallEnd j) = small j := by
  apply Matching.ext
  intro x
  fin_cases i <;> fin_cases j <;> fin_cases x <;> decide

theorem small_edge_unique {a b : Fin 4} (hab : a ≠ b) :
    ∃ j : Fin 3, ∀ i : Fin 3, (small i).mate a = b ↔ i = j := by
  fin_cases a <;> fin_cases b <;> first | exact (hab rfl).elim | decide

/-- The exceptional two-gene case: arbitrary target-dependent rates are exactly
the generators for which every adjacency bit is strongly lumpable. -/
theorem two_gene_classification (q : Matching (Fin 4) → Matching (Fin 4) → ℝ) :
    AdjacencyLumpable q ↔ TargetRates q := by
  constructor
  · intro h
    refine ⟨fun j => q (small (other j)) (small j), ?_⟩
    intro i j hij
    have hi : (small i).mate 0 ≠ smallEnd j := fun he => hij ((small_presence i j).mp he)
    have hk : (small (other j)).mate 0 ≠ smallEnd j :=
      fun he => other_ne j ((small_presence (other j) j).mp he)
    have hh := (h 0 (smallEnd j) (small_end_ne j)).1
      (small i) (small (other j)) hi hk
    simpa only [gain_eq q (small i) (small_end_ne j) hi,
      gain_eq q (small (other j)) (small_end_ne j) hk, small_force] using hh
  · rintro ⟨r, hr⟩ a b hab
    obtain ⟨j, hj⟩ := small_edge_unique hab
    constructor
    · intro M N hM hN
      obtain ⟨i, rfl⟩ := small_exhaust M
      obtain ⟨k, rfl⟩ := small_exhaust N
      have hij : i ≠ j := fun he => hM ((hj i).mpr he)
      have hkj : k ≠ j := fun he => hN ((hj k).mpr he)
      have hiF : force (small i) a b = small j := by
        obtain ⟨l, hl⟩ := small_exhaust (force (small i) a b)
        have he : (small l).mate a = b := by rw [← hl]; exact force_left _ hab
        have hlj := (hj l).mp he
        simpa only [hlj] using hl
      have hkF : force (small k) a b = small j := by
        obtain ⟨l, hl⟩ := small_exhaust (force (small k) a b)
        have he : (small l).mate a = b := by rw [← hl]; exact force_left _ hab
        have hlj := (hj l).mp he
        simpa only [hlj] using hl
      rw [gain_eq q (small i) hab hM, gain_eq q (small k) hab hN, hiF, hkF,
        hr i j hij, hr k j hkj]
    · intro M N hM hN
      obtain ⟨i, rfl⟩ := small_exhaust M
      obtain ⟨k, rfl⟩ := small_exhaust N
      have hi := (hj i).mp hM
      have hk := (hj k).mp hN
      subst i
      subst k
      rfl

theorem two_gene_nonuniform : AdjacencyLumpable smallRate ∧ ¬Uniform smallRate := by
  constructor
  · apply (two_gene_classification smallRate).mpr
    refine ⟨fun j => ((smallEnd j).val : ℝ), ?_⟩
    intro i j _
    unfold smallRate
    rw [(small_presence j j).mpr rfl]
  · rintro ⟨c, hc⟩
    have h₁ := hc (small 0) (small 1)
      ⟨0, 2, by decide, by decide, (small_force 0 1).symm⟩
    have h₂ := hc (small 0) (small 2)
      ⟨0, 3, by decide, by decide, (small_force 0 2).symm⟩
    norm_num [smallRate, small, smallMate] at h₁ h₂
    linarith

end AdjacencyRigidity
