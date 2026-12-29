module

public import ConfidenceQDS.Gadget

@[expose] public section
namespace ConfidenceQDS

variable {n : ℕ}

/-- One-element replacements connect the four-subsets.  The recursion removes
one element of `S \ T`, so at most four local exchanges are needed. -/
theorem exchange_connects (W : Finset (Fin n) → ℝ)
    (hex : ∀ R : Finset (Fin n), R.card = 3 →
      ∀ a b : Fin n, a ∉ R → b ∉ R → W (insert a R) = W (insert b R)) :
    UniformOnQuartets W := by
  classical
  intro S T hS hT
  suffices aux : ∀ k : ℕ, ∀ S : Finset (Fin n), S.card = 4 →
      (S \ T).card = k → W S = W T from aux (S \ T).card S hS rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro S hS hk
    by_cases hST : S = T
    · simp [hST]
    have haex : ∃ a, a ∈ S ∧ a ∉ T := by
      by_contra h
      push Not at h
      exact hST (Finset.eq_of_subset_of_card_le h (by omega))
    have hbex : ∃ b, b ∈ T ∧ b ∉ S := by
      by_contra h
      push Not at h
      exact hST (Finset.eq_of_subset_of_card_le h (by omega)).symm
    obtain ⟨a, haS, haT⟩ := haex
    obtain ⟨b, hbT, hbS⟩ := hbex
    let R := S.erase a
    let S' := insert b R
    have hR : R.card = 3 := by
      dsimp [R]
      rw [Finset.card_erase_of_mem haS, hS]
    have haR : a ∉ R := by simp [R]
    have hbR : b ∉ R := by simp [R, hbS]
    have hS' : S'.card = 4 := by
      simp [S', hbR, hR]
    have hdiff : S' \ T = (S \ T).erase a := by
      ext z
      simp only [S', R, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨hzb | hza, hzT⟩
        · subst z; exact (hzT hbT).elim
        · exact ⟨hza.1, hza.2, hzT⟩
      · rintro ⟨hza, hzS, hzT⟩
        exact ⟨Or.inr ⟨hza, hzS⟩, hzT⟩
    have ham : a ∈ S \ T := Finset.mem_sdiff.mpr ⟨haS, haT⟩
    have hlt : (S' \ T).card < k := by
      rw [hdiff, Finset.card_erase_of_mem ham, hk]
      have hp : 0 < k := by
        rw [← hk]
        exact Finset.card_pos.mpr ⟨a, ham⟩
      omega
    have hstep : W S = W S' := by
      have hh := hex R hR a b haR hbR
      simpa [S', R, Finset.insert_erase haS] using hh
    exact hstep.trans (ih _ hlt S' hS' rfl)

theorem exchange_from_five (W : Finset (Fin n) → ℝ)
    (hex : ∀ F : Five n, W {F.a,F.r,F.s,F.t} = W {F.b,F.r,F.s,F.t}) :
    UniformOnQuartets W := by
  classical
  apply exchange_connects W
  intro R hR a b ha hb
  by_cases hab : a = b
  · simp [hab]
  obtain ⟨r,s,t,hrs,hrt,hst,rfl⟩ := Finset.card_eq_three.mp hR
  have har : a ≠ r := by intro h; subst a; simp at ha
  have has : a ≠ s := by intro h; subst a; simp at ha
  have hat : a ≠ t := by intro h; subst a; simp at ha
  have hbr : b ≠ r := by intro h; subst b; simp at hb
  have hbs : b ≠ s := by intro h; subst b; simp at hb
  have hbt : b ≠ t := by intro h; subst b; simp at hb
  let F : Five n := ⟨a,b,r,s,t,hab,har,has,hat,hbr,hbs,hbt,hrs,hrt,hst⟩
  exact hex F

/-- Universal additivity on binary caterpillars already forces the confidence
weight of every four-subset to be equal.  No sign assumption on weights is used. -/
theorem universal_rigidity (W : Finset (Fin n) → ℝ)
    (h : UniversalCherryAdditivity W) : UniformOnQuartets W := by
  exact exchange_from_five W (local_exchange W h)

theorem five_card_left (F : Five n) : ({F.a,F.r,F.s,F.t} : Finset (Fin n)).card = 4 := by
  simp [F.ar, F.as_, F.at_, F.rs, F.rt, F.st]

theorem five_card_right (F : Five n) : ({F.b,F.r,F.s,F.t} : Finset (Fin n)).card = 4 := by
  simp [F.br, F.bs, F.bt, F.rs, F.rt, F.st]

/-- A finite family of genuine caterpillar switches detects exactly whether
the weights are constant.  This gives a constructive certificate for every
nonuniform weighting, on an arbitrary number of taxa. -/
theorem uniform_iff_switches (W : Finset (Fin n) → ℝ) :
    UniformOnQuartets W ↔ ∀ F : Five n,
      cherryDefect W (rankTwo F) F - cherryDefect W (rankOne F) F = 0 := by
  constructor
  · intro h F
    rw [local_defect_identity, h _ _ (five_card_left F) (five_card_right F)]
    ring
  · intro h
    apply exchange_from_five W
    intro F
    have he := local_defect_identity W F
    have hz := h F
    linarith

theorem nonuniform_has_caterpillar_witness (W : Finset (Fin n) → ℝ)
    (h : ¬ UniformOnQuartets W) :
    ∃ F : Five n,
      cherryDefect W (rankOne F) F ≠ 0 ∨ cherryDefect W (rankTwo F) F ≠ 0 := by
  by_contra hn
  push Not at hn
  apply h
  rw [uniform_iff_switches]
  intro F
  rcases hn F with ⟨h1,h2⟩
  rw [h1,h2]
  ring

/-- Additive corrections at leaves cannot repair a nonzero four-point defect. -/
theorem pendant_corrections_cancel {α : Type*} (d : α → α → ℝ) (h : α → ℝ)
    (a b r s : α) :
    ((d a r + h a + h r) + (d b s + h b + h s) -
      (d a s + h a + h s) - (d b r + h b + h r)) =
      d a r + d b s - d a s - d b r := by ring

end ConfidenceQDS
