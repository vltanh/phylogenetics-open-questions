module

public import FrequencyUniqueness.Shores

@[expose] public section
noncomputable section

namespace FrequencyUniqueness

private theorem dose_homo : ∀ a b c : Bool,
    dosage a b = dosage c c → a = c ∧ b = c := by decide

private theorem other_bool : ∀ a b : Bool, a ≠ b → b = !a := by decide

private theorem equal_dose_hetero : ∀ a b c d : Bool,
    a ≠ b → dosage a b = dosage c d → c ≠ d := by decide

/-- Relative phase is fixed once the two cross gametes are forced. -/
private theorem two_locus_boolean : ∀ a b c d x y u v : Bool,
    ¬(x = a ∧ y = b) → ¬((!x) = a ∧ (!y) = b) →
    ¬(u = c ∧ v = d) → ¬((!u) = c ∧ (!v) = d) →
    ¬(a = c ∧ (!b) = d) → ¬((!a) = c ∧ b = d) →
    (x = y ↔ u = v) := by decide

private theorem anchored_boolean : ∀ a b c d : Bool,
    (a = b ↔ c = d) → c = a → d = b := by decide

private theorem reversed_boolean : ∀ a b c d : Bool,
    (a = b ↔ c = d) → c ≠ a → d = !b := by decide

theorem homozygote_preserved {n m : ℕ} {H K : Matrix n m}
    (hg : SameGenotypes H K) (i : Fin n) (c : Fin m) (b : Bool)
    (h0 : H (i, false) c = b) (h1 : H (i, true) c = b) :
    K (i, false) c = b ∧ K (i, true) c = b := by
  apply dose_homo
  simpa [h0, h1] using (hg i c).symm

theorem missing_gamete_forces_pattern {n m : ℕ} {H K : Matrix n m}
    (hh : BothHomozygotes H) (hg : SameGenotypes H K)
    (c d : Fin m) (a b : Bool)
    (hmiss : ∀ x, ¬(H x c = a ∧ H x d = b)) :
    ∃ x, K x c = a ∧ K x d = !b := by
  obtain ⟨i, hi0, hi1⟩ := hh c a
  have hd0 : H (i, false) d = !b := by
    have hn : H (i, false) d ≠ b := fun h => hmiss (i, false) ⟨hi0, h⟩
    cases h : H (i, false) d <;> cases b <;> simp_all
  have hd1 : H (i, true) d = !b := by
    have hn : H (i, true) d ≠ b := fun h => hmiss (i, true) ⟨hi1, h⟩
    cases h : H (i, true) d <;> cases b <;> simp_all
  exact ⟨(i, false), (homozygote_preserved hg i c a hi0 hi1).1,
    (homozygote_preserved hg i d (!b) hd0 hd1).1⟩

theorem heterozygous_relative_phase {n m : ℕ} {H K : Matrix n m}
    (hH : Compatible H) (hK : Compatible K) (hh : BothHomozygotes H)
    (hg : SameGenotypes H K) (i : Fin n) (c d : Fin m)
    (hc : H (i, false) c ≠ H (i, true) c)
    (hd : H (i, false) d ≠ H (i, true) d) :
    (H (i, false) c = H (i, false) d ↔ K (i, false) c = K (i, false) d) := by
  obtain ⟨a, b, hmiss⟩ := hH c d
  obtain ⟨e, f, kmiss⟩ := hK c d
  have hc' := other_bool _ _ hc
  have hd' := other_bool _ _ hd
  have kc := other_bool _ _ (equal_dose_hetero _ _ _ _ hc (hg i c))
  have kd := other_bool _ _ (equal_dose_hetero _ _ _ _ hd (hg i d))
  obtain ⟨x, hxc, hxd⟩ := missing_gamete_forces_pattern hh hg c d a b hmiss
  obtain ⟨y, hyd, hyc⟩ := missing_gamete_forces_pattern hh hg d c b a
    (fun z hz => hmiss z ⟨hz.2, hz.1⟩)
  apply two_locus_boolean a b e f
  · exact hmiss (i, false)
  · rw [← hc', ← hd']
    exact hmiss (i, true)
  · exact kmiss (i, false)
  · rw [← kc, ← kd]
    exact kmiss (i, true)
  · rintro ⟨ha, hb⟩
    exact kmiss x ⟨hxc.trans ha, hxd.trans hb⟩
  · rintro ⟨ha, hb⟩
    exact kmiss y ⟨hyc.trans ha, hyd.trans hb⟩

/-- The both-homozygotes criterion of Bafna, Gusfield, Lancia and Yooseph. -/
theorem both_homozygotes_unique {n m : ℕ} (H : Matrix n m)
    (hH : Compatible H) (hh : BothHomozygotes H) : UniquePhase H := by
  intro K hK hg i
  by_cases he : ∃ c, H (i, false) c ≠ H (i, true) c
  · obtain ⟨c, hc⟩ := he
    by_cases ha : K (i, false) c = H (i, false) c
    · left
      have hfirst : K (i, false) = H (i, false) := by
        funext d
        by_cases hd : H (i, false) d = H (i, true) d
        · exact (homozygote_preserved hg i d _ rfl hd.symm).1
        · exact anchored_boolean _ _ _ _
            (heterozygous_relative_phase hH hK hh hg i c d hc hd) ha
      refine ⟨hfirst, ?_⟩
      funext d
      by_cases hd : H (i, false) d = H (i, true) d
      · exact (homozygote_preserved hg i d _ hd rfl).2
      · have hotherH := other_bool _ _ hd
        have hotherK := other_bool _ _ (equal_dose_hetero _ _ _ _ hd (hg i d))
        rw [hotherK, hfirst, hotherH]
    · right
      have hfirst : K (i, false) = H (i, true) := by
        funext d
        by_cases hd : H (i, false) d = H (i, true) d
        · exact (homozygote_preserved hg i d _ hd rfl).1
        · have h := reversed_boolean _ _ _ _
            (heterozygous_relative_phase hH hK hh hg i c d hc hd) ha
          exact h.trans (other_bool _ _ hd).symm
      refine ⟨hfirst, ?_⟩
      funext d
      by_cases hd : H (i, false) d = H (i, true) d
      · exact (homozygote_preserved hg i d _ rfl hd.symm).2
      · have hotherH := other_bool _ _ hd
        have hotherK := other_bool _ _ (equal_dose_hetero _ _ _ _ hd (hg i d))
        rw [hotherK, hfirst, hotherH]
        simp
  · left
    have hhomo : ∀ c, H (i, false) c = H (i, true) c := by simpa using he
    constructor
    · funext c
      exact (homozygote_preserved hg i c _ rfl (hhomo c).symm).1
    · funext c
      exact (homozygote_preserved hg i c _ (hhomo c) rfl).2

theorem witness_certificate_unique {n m : ℕ} (H : Matrix n m) (hH : Compatible H)
    (hhit : ∀ A ∈ minimalShoreFamily (shores H), Hit A) : UniquePhase H :=
  both_homozygotes_unique H hH (hitting_witnesses_gives_homozygotes H hhit)

end FrequencyUniqueness
