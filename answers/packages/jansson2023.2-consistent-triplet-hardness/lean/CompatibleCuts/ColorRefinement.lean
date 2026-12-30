module

public import CompatibleCuts.Defs

@[expose] public section
namespace CompatibleCuts

open Finset

variable {V C : Type*} [Fintype V] [DecidableEq V]
  [Fintype C] [DecidableEq C]

/-- Any coloring can be split into exactly `|C|` nonempty classes, without
identifying any pair it previously separated, when there are enough vertices. -/
theorem exists_surjective_refinement (c : V → C)
    (hcard : Fintype.card C ≤ Fintype.card V) :
    ∃ d : V → C, Function.Surjective d ∧ RefinesColoring c d := by
  classical
  let candidates : Finset (V → C) := univ.filter (RefinesColoring c)
  have self_mem : c ∈ candidates := by
    simp [candidates, RefinesColoring]
  obtain ⟨d, hd, hmax⟩ := candidates.exists_max_image
    (fun f => (univ.image f).card) ⟨c, self_mem⟩
  have href : RefinesColoring c d := (mem_filter.mp hd).2
  refine ⟨d, ?_, href⟩
  by_contra hsurj
  obtain ⟨z, hz⟩ : ∃ z : C, ∀ v, d v ≠ z := by
    simpa only [Function.Surjective, not_forall, not_exists] using hsurj
  have zout : z ∉ univ.image d := by
    simp only [mem_image, mem_univ, true_and, not_exists]
    exact hz
  have hninj : ¬ Function.Injective d := by
    intro hinj
    have hsmall : (univ.image d).card < (univ : Finset C).card := by
      apply card_lt_card
      exact Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, fun heq => zout (heq.symm ▸ mem_univ z)⟩
    rw [card_image_of_injective _ hinj, card_univ, card_univ] at hsmall
    omega
  obtain ⟨x, y, hxy, hne⟩ : ∃ x y : V, d x = d y ∧ x ≠ y := by
    have h : ∃ x y : V, ∃ (_ : d x = d y), x ≠ y := by
      simpa only [Function.Injective, not_forall, not_imp] using hninj
    obtain ⟨x, y, hxy, hne⟩ := h
    exact ⟨x, y, hxy, hne⟩
  let d' : V → C := fun v => if v = x then z else d v
  have href' : RefinesColoring c d' := by
    intro u v huv
    have old := href u v huv
    by_cases hu : u = x
    · subst u
      by_cases hv : v = x
      · subst v
        exact False.elim (old rfl)
      · simpa [d', hv] using Ne.symm (hz v)
    · by_cases hv : v = x
      · subst v
        simpa [d', hu] using hz u
      · simpa [d', hu, hv] using old
  have d'mem : d' ∈ candidates := by simp [candidates, href']
  have hrange : univ.image d' = insert z (univ.image d) := by
    ext w
    constructor
    · intro hw
      obtain ⟨v, _, hv⟩ := mem_image.mp hw
      by_cases vx : v = x
      · exact mem_insert.mpr (Or.inl (by simpa [d', vx] using hv.symm))
      · exact mem_insert.mpr (Or.inr (mem_image.mpr
          ⟨v, mem_univ _, by simpa [d', vx] using hv⟩))
    · intro hw
      rcases mem_insert.mp hw with rfl | hw
      · exact mem_image.mpr ⟨x, mem_univ _, by simp [d']⟩
      · obtain ⟨v, _, hv⟩ := mem_image.mp hw
        by_cases vx : v = x
        · refine mem_image.mpr ⟨y, mem_univ _, ?_⟩
          have hyx : y ≠ x := Ne.symm hne
          simp only [d', ite_eq_right hyx]
          exact hxy.symm.trans (vx ▸ hv)
        · exact mem_image.mpr ⟨v, mem_univ _, by simpa [d', vx] using hv⟩
  have bigger : (univ.image d').card = (univ.image d).card + 1 := by
    rw [hrange, card_insert_of_notMem zout]
  have := hmax d' d'mem
  omega

omit [Fintype V] [DecidableEq V] [Fintype C] in
theorem cutScore_mono_refinement (E : Finset (V × V)) {c d : V → C}
    (h : RefinesColoring c d) : cutScore E c ≤ cutScore E d := by
  classical
  apply sum_le_sum
  intro e _
  by_cases he : c e.1 = c e.2
  · simp [indicator, he]
  · simp [indicator, he, h _ _ he]

theorem exists_surjective_cut (E : Finset (V × V)) (c : V → C)
    (hcard : Fintype.card C ≤ Fintype.card V) :
    ∃ d : V → C, Function.Surjective d ∧ cutScore E c ≤ cutScore E d := by
  obtain ⟨d, hd, href⟩ := exists_surjective_refinement c hcard
  exact ⟨d, hd, cutScore_mono_refinement E href⟩

omit [Fintype V] [DecidableEq V] [Fintype C] in
/-- Relabel a finite palette by `Fin k`; this preserves every crossing edge. -/
theorem encode_colors (E : Finset (V × V)) (D : Finset C) {k : ℕ}
    (hcard : D.card = k) (c : V → C) (hc : ∀ v, c v ∈ D) :
    ∃ d : V → Fin k, cutScore E d = cutScore E c := by
  classical
  let e : D ≃ Fin k := Fintype.equivFinOfCardEq (by simpa using hcard)
  let d : V → Fin k := fun v => e ⟨c v, hc v⟩
  refine ⟨d, ?_⟩
  apply sum_congr rfl
  intro uv _
  have heq : d uv.1 = d uv.2 ↔ c uv.1 = c uv.2 := by
    constructor
    · intro h
      exact congrArg Subtype.val (e.injective h)
    · intro h
      exact congrArg e (Subtype.ext h)
  by_cases h : c uv.1 = c uv.2
  · simp [indicator, h, heq.mpr h]
  · have hd : d uv.1 ≠ d uv.2 := fun h' => h (heq.mp h')
    simp [indicator, h, hd]

end CompatibleCuts
