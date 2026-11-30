import LocusColor.Defs

namespace LocusColor

universe u v w

variable {V : Type u} {E : Type v} {C : Type w}

/-- One omitted color per locus is an exact certificate for the local constraints. -/
theorem noRainbow_iff_missing (I : E → V → Prop) (c : V → C) :
    NoRainbow I c ↔ ∃ m : E → C, ∀ e x, I e x → c x ≠ m e := by
  classical
  constructor
  · intro h
    have hm : ∀ e, ∃ a, ∀ x, I e x → c x ≠ a := by
      intro e
      by_contra hn
      apply h e
      intro a
      by_contra ha
      apply hn
      refine ⟨a, ?_⟩
      intro x hx heq
      exact ha ⟨x, hx, heq⟩
    choose m hm using hm
    exact ⟨m, hm⟩
  · rintro ⟨m, hm⟩ e hr
    obtain ⟨x, hx, hc⟩ := hr (m e)
    exact hm e x hx hc

/-- Surjectivity is exactly a distinct representative for every color plus local availability. -/
theorem surjective_palette_iff (A : V → C → Prop) :
    (∃ c : V → C, Function.Surjective c ∧ ∀ x, A x (c x)) ↔
      (∀ x, ∃ a, A x a) ∧
        ∃ r : C → V, Function.Injective r ∧ ∀ a, A (r a) a := by
  classical
  constructor
  · rintro ⟨c, hc, hA⟩
    choose r hr using hc
    refine ⟨fun x => ⟨c x, hA x⟩, r, ?_, ?_⟩
    · intro a b hab
      calc
        a = c (r a) := (hr a).symm
        _ = c (r b) := congrArg c hab
        _ = b := hr b
    · intro a
      simpa only [hr a] using hA (r a)
  · rintro ⟨hA, r, hr, hAr⟩
    let c : V → C := fun x =>
      if h : ∃ a, r a = x then Classical.choose h else Classical.choose (hA x)
    have hcr : ∀ a, c (r a) = a := by
      intro a
      have he : ∃ b, r b = r a := ⟨a, rfl⟩
      have hh : Classical.choose he = a := hr (Classical.choose_spec he)
      simpa only [c, dif_pos he] using hh
    refine ⟨c, fun a => ⟨r a, hcr a⟩, ?_⟩
    intro x
    by_cases hx : ∃ a, r a = x
    · have hh := hAr (Classical.choose hx)
      rw [Classical.choose_spec hx] at hh
      simpa only [c, dif_pos hx] using hh
    · simpa only [c, dif_neg hx] using Classical.choose_spec (hA x)

theorem feasible_iff_missing_palette (I : E → V → Prop) (L : V → C → Prop) :
    Feasible I L ↔ ∃ m : E → C,
      ∃ c : V → C, Function.Surjective c ∧ ∀ x, Palette I L m x (c x) := by
  constructor
  · rintro ⟨c, hc, hL, hN⟩
    obtain ⟨m, hm⟩ := (noRainbow_iff_missing I c).mp hN
    exact ⟨m, c, hc, fun x => ⟨hL x, fun e he => hm e x he⟩⟩
  · rintro ⟨m, c, hc, hP⟩
    refine ⟨c, hc, fun x => (hP x).1, ?_⟩
    exact (noRainbow_iff_missing I c).mpr
      ⟨m, fun e x hx => (hP x).2 e hx⟩

theorem feasible_iff_candidate [Fintype V] [DecidableEq V] [Finite C]
    (I : E → V → Prop) (L : V → C → Prop) :
    Feasible I L ↔ ∃ m : E → C, CandidatePass I L m := by
  classical
  rw [feasible_iff_missing_palette]
  apply exists_congr
  intro m
  rw [surjective_palette_iff]
  unfold CandidatePass
  apply and_congr_right
  intro _
  simpa only [AllowedVertices, Finset.mem_filter, Finset.mem_univ, true_and]
    using (Finset.all_card_le_biUnion_card_iff_existsInjective'
      (AllowedVertices I L m)).symm

/-- A failed branch has a short local certificate: an empty palette or a Hall defect. -/
theorem candidate_failure_iff [Fintype V] [DecidableEq V]
    (I : E → V → Prop) (L : V → C → Prop) (m : E → C) :
    ¬ CandidatePass I L m ↔
      (∃ x, ∀ a, ¬ Palette I L m x a) ∨
        ∃ S : Finset C, (S.biUnion (AllowedVertices I L m)).card < S.card := by
  classical
  simp only [CandidatePass, not_and_or, not_forall, not_exists, not_le]

/-- The four-way partition definition is the standard published decisiveness criterion. -/
theorem decisive_iff_not_feasible (I : E → V → Prop) :
    Decisive I ↔ ¬ Feasible I (fun (_ : V) (_ : Fin 4) => True) := by
  classical
  constructor
  · intro h hd
    obtain ⟨c, hc, _, hN⟩ := hd
    obtain ⟨e, he⟩ := h c hc
    exact hN e he
  · intro h c hc
    by_contra hn
    apply h
    refine ⟨c, hc, fun _ => trivial, ?_⟩
    intro e he
    exact hn ⟨e, he⟩

theorem decisive_iff_all_fail [Fintype V] [DecidableEq V]
    (I : E → V → Prop) :
    Decisive I ↔ ∀ m : E → Fin 4,
      ¬ CandidatePass I (fun (_ : V) (_ : Fin 4) => True) m := by
  rw [decisive_iff_not_feasible, feasible_iff_candidate, not_exists]

open scoped Classical in
theorem missing_map_count [Fintype E] [Fintype C] :
    Fintype.card (E → C) = Fintype.card C ^ Fintype.card E := by
  simp

theorem hall_subset_count [Fintype C] :
    Fintype.card (Finset C) = 2 ^ Fintype.card C := by
  exact Fintype.card_finset

theorem four_color_work_bound (n k : ℕ) :
    WorkBound n k 4 = 4 ^ k * (4 * n * k + 20 * n + 1) := by
  unfold WorkBound
  norm_num
  ring

end LocusColor
