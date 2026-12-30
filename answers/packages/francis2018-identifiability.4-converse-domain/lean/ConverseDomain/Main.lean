import ConverseDomain.Defs

namespace ConverseDomain

open scoped BigOperators

variable {V : Type*} [DecidableEq V]

theorem valid_choice_exists (P : V → Finset V) (root : V)
    (hP : ∀ v, v ≠ root → (P v).Nonempty) :
    ∃ c, ValidChoice P root c := by
  classical
  have h : ∀ v, ∃ w, v ≠ root → w ∈ P v := by
    intro v
    by_cases hv : v = root
    · exact ⟨root, fun hne => False.elim (hne hv)⟩
    · obtain ⟨w, hw⟩ := hP v hv
      exact ⟨w, fun _ => hw⟩
  choose c hc using h
  exact ⟨c, hc⟩

theorem choice_with_value (P : V → Finset V) (root v w : V)
    (hP : ∀ z, z ≠ root → (P z).Nonempty)
    (hw : w ∈ P v) :
    ∃ c, ValidChoice P root c ∧ c v = w := by
  classical
  obtain ⟨c, hc⟩ := valid_choice_exists P root hP
  refine ⟨Function.update c v w, ?_, by simp⟩
  intro z hz
  by_cases hzv : z = v
  · subst z
    simpa using hw
  · simpa [Function.update, hzv, Ne.symm hzv] using hc z hz

theorem all_choices_keep_iff (P : V → Finset V) (root u v : V)
    (hroot : P root = ∅)
    (hP : ∀ z, z ≠ root → (P z).Nonempty)
    (hu : u ∈ P v) :
    (∀ c, ValidChoice P root c → c v = u) ↔ P v = {u} := by
  constructor
  · intro h
    apply Finset.ext
    intro w
    simp only [Finset.mem_singleton]
    constructor
    · intro hw
      obtain ⟨c, hc, hcv⟩ := choice_with_value P root v w hP hw
      exact hcv.symm.trans (h c hc)
    · intro hwu
      simpa [hwu] using hu
  · intro hs c hc
    have hv : v ≠ root := by
      intro h
      subst v
      simpa [hroot] using hu
    simpa [hs] using hc v hv

private theorem mem_ne_of_nonempty_ne_singleton (s : Finset V) (u : V)
    (hs : s.Nonempty) (hne : s ≠ {u}) :
    ∃ w ∈ s, w ≠ u := by
  classical
  by_contra h
  have hall : ∀ w ∈ s, w = u := by
    intro w hw
    by_contra hwu
    exact h ⟨w, hw, hwu⟩
  obtain ⟨w, hw⟩ := hs
  have hu : u ∈ s := by simpa [hall w hw] using hw
  apply hne
  ext z
  simp only [Finset.mem_singleton]
  exact ⟨hall z, fun hz => by simpa [hz] using hu⟩

theorem avoiding_choice_exists (P : V → Finset V) (root u : V)
    (hP : ∀ v, v ≠ root → (P v).Nonempty)
    (hnot : ∀ v, P v ≠ {u}) :
    ∃ c, ValidChoice P root c ∧ ∀ v, v ≠ root → c v ≠ u := by
  classical
  have h : ∀ v, ∃ w, v ≠ root → w ∈ P v ∧ w ≠ u := by
    intro v
    by_cases hv : v = root
    · exact ⟨root, fun hne => False.elim (hne hv)⟩
    · obtain ⟨w, hw, hwu⟩ :=
        mem_ne_of_nonempty_ne_singleton (P v) u (hP v hv) (hnot v)
      exact ⟨w, fun _ => ⟨hw, hwu⟩⟩
  choose c hc using h
  exact ⟨c, fun v hv => (hc v hv).1, fun v hv => (hc v hv).2⟩

theorem all_choices_have_child_iff (P : V → Finset V) (root u : V)
    (hroot : P root = ∅)
    (hP : ∀ v, v ≠ root → (P v).Nonempty) :
    (∀ c, ValidChoice P root c → ∃ v, Keeps root c u v) ↔
      ∃ v, P v = {u} := by
  constructor
  · intro h
    by_contra hn
    have hnot : ∀ v, P v ≠ {u} := by
      intro v hv
      exact hn ⟨v, hv⟩
    obtain ⟨c, hc, havoid⟩ := avoiding_choice_exists P root u hP hnot
    obtain ⟨v, hv, hcv⟩ := h c hc
    exact havoid v hv hcv
  · rintro ⟨v, hv⟩ c hc
    have hvr : v ≠ root := by
      intro h
      subst v
      have : u ∈ P root := by simp [hv]
      simpa [hroot] using this
    refine ⟨v, hvr, ?_⟩
    simpa [hv] using hc v hvr

theorem all_switchings_domain_iff (P : V → Finset V) (root : V)
    (hroot : P root = ∅)
    (hP : ∀ v, v ≠ root → (P v).Nonempty) :
    AllSwitchingsDomain P root ↔ LocalCriterion P root := by
  constructor
  · rintro ⟨hr, hi⟩
    constructor
    · intro v hv
      exact (all_choices_keep_iff P root root v hroot hP hv).mp
        (fun c hc => hr c hc v hv)
    · intro u hur hu
      exact (all_choices_have_child_iff P root u hroot hP).mp
        (fun c hc => hi c hc u hur hu)
  · rintro ⟨hr, hi⟩
    constructor
    · intro c hc v hv
      exact (all_choices_keep_iff P root root v hroot hP hv).mpr
        (hr v hv) c hc
    · intro c hc u hur hu
      exact (all_choices_have_child_iff P root u hroot hP).mpr
        (hi u hur hu) c hc

section Words

variable {S S' A : Type*} [Fintype S] [Fintype S']

theorem tail_law_equiv (e : S ≃ S')
    (T : S → S → ℝ) (E : S → A → ℝ)
    (T' : S' → S' → ℝ) (E' : S' → A → ℝ)
    (hT : ∀ s t, T' (e s) (e t) = T s t)
    (hE : ∀ s a, E' (e s) a = E s a)
    (w : List A) (s : S) :
    tailLaw T' E' w (e s) = tailLaw T E w s := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    simp only [tailLaw]
    calc
      (∑ t', T' (e s) t' * E' t' a * tailLaw T' E' w t') =
          ∑ t, T' (e s) (e t) * E' (e t) a * tailLaw T' E' w (e t) :=
        (Equiv.sum_comp e _).symm
      _ = ∑ t, T s t * E t a * tailLaw T E w t := by
        apply Finset.sum_congr rfl
        intro t _
        rw [hT, hE, ih]

theorem word_law_equiv (e : S ≃ S')
    (π : S → ℝ) (T : S → S → ℝ) (E : S → A → ℝ)
    (π' : S' → ℝ) (T' : S' → S' → ℝ) (E' : S' → A → ℝ)
    (hπ : ∀ s, π' (e s) = π s)
    (hT : ∀ s t, T' (e s) (e t) = T s t)
    (hE : ∀ s a, E' (e s) a = E s a)
    (w : List A) :
    wordLaw π' T' E' w = wordLaw π T E w := by
  cases w with
  | nil => rfl
  | cons a w =>
    simp only [wordLaw]
    calc
      (∑ s', π' s' * E' s' a * tailLaw T' E' w s') =
          ∑ s, π' (e s) * E' (e s) a * tailLaw T' E' w (e s) :=
        (Equiv.sum_comp e _).symm
      _ = ∑ s, π s * E s a * tailLaw T E w s := by
        apply Finset.sum_congr rfl
        intro s _
        rw [hπ, hE, tail_law_equiv e T E T' E' hT hE]

end Words

end ConverseDomain
