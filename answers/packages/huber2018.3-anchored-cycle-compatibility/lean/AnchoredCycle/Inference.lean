module

public import AnchoredCycle.Choices
public import AnchoredCycle.Search

@[expose] public section

namespace AnchoredCycle.Window

open Finset
variable {α : Type*} [LinearOrder α] {U : Finset α} {F : Finset (Qnet α)}
  {t : Search.Plan (Finset α)} {x : Finset α → Qnet α}

/-- `lem:scope` Every support occurs in the plan. -/
theorem covers_slots (ht : Covers U t) (p : Finset α) :
    p ∈ Search.slots panels t ↔ p ∈ U.powersetCard 4 := by
  unfold Search.slots
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨Y,hY,hp⟩
    exact powersetCard_mono (ht.1 Y hY).1 (mem_panels.mp hp)
  · intro hp
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hp
    obtain ⟨Z,hZ,h⟩ := ht.2 p hs (by omega)
    exact ⟨Z, hZ, mem_panels.mpr (mem_powersetCard.mpr ⟨h,hc⟩)⟩

variable [Fintype α]

/-- `lem:scope` Each test reads its own panel of supports. -/
theorem test_local : Search.Local (panels (α := α)) test := by
  intro Y x y he
  have eq : rows Y x = rows Y y := image_congr (fun p hp => he p (mem_panels.mpr hp))
  unfold test
  rw [eq]

/-- `lem:scope` Local tests enforce the global dense conditions. -/
theorem legal_meets (ht : Covers U t) (h : ∀ p ∈ U.powersetCard 4, x p ∈ options p) :
    Legal (rows U x) ↔ Search.Meets test t x := by
  rw [legal_iff_windows (rows_valid h)]
  simp only [Search.Meets, test, decide_eq_true_eq]
  constructor
  · intro hw Y hY
    have hy := ht.1 Y hY
    rw [← rows_restrict h hy.1]
    exact hw Y hy.1 hy.2
  · intro hw Y hy hc
    rw [rows_restrict h hy]
    obtain ⟨Z,hZ,h'⟩ := ht.2 Y hy hc
    have hh := restrict_legal (hw Z hZ) Y
    rwa [rows_restrict (fun p hp => h _ (powersetCard_mono (ht.1 Z hZ).1 hp)) h'] at hh

theorem solve_domains (ht : Covers U t) (D : Finset α → List (Qnet α))
    (hd : ∀ p ∈ U.powersetCard 4, ∀ q ∈ D p, q ∈ options p) :
    Search.solve panels test D t ∅ (fun _ => .cut ∅) = true ↔
      ∃ x, (∀ p ∈ U.powersetCard 4, x p ∈ D p) ∧ Legal (rows U x) := by
  rw [Search.solve_spec test_local]
  apply exists_congr
  intro x
  simp only [Search.Allowed, covers_slots ht, notMem_empty, ↓reduceIte]
  exact and_congr_right fun h => (legal_meets ht (fun p hp => hd p hp _ (h p hp))).symm

/-- `thm:infer` The solver decides existence of a dense completion. -/
theorem run_spec (hF : Valid U F) (ht : Covers U t) :
    run t F = true ↔ Possible U F := by
  unfold run Possible
  rw [solve_domains ht (Choice F) (fun _ _ _ h => (List.mem_filter.mp h).1)]
  apply exists_congr
  intro x
  rw [choice_iff hF]
  unfold Extends Complete
  tauto

/-- `thm:infer` Forbidding a candidate detects logical consequence. -/
theorem mandatory_spec (hF : Valid U F) (ht : Covers U t) (q : Qnet α) :
    mandatory t F q = true ↔ Forced U F q := by
  let D := fun p => (Choice F p).filter (· != q)
  have hd : ∀ p ∈ U.powersetCard 4, ∀ r ∈ D p, r ∈ options p :=
    fun _ _ _ h => (List.mem_filter.mp (List.mem_filter.mp h).1).1
  have hD (x : Finset α → Qnet α) :
      (∀ p ∈ U.powersetCard 4, x p ∈ D p) ↔
        (∀ p ∈ U.powersetCard 4, x p ∈ Choice F p) ∧ q ∉ rows U x := by
    simp only [D, List.mem_filter, bne_iff_ne, rows, mem_image, not_exists, not_and]
    exact ⟨fun h => ⟨fun p hp => (h _ hp).1, fun p hp => (h _ hp).2⟩,
      fun h p hp => ⟨h.1 _ hp, h.2 _ hp⟩⟩
  change (!Search.solve panels test D t ∅ (fun _ => .cut ∅)) = true ↔ _
  rw [Bool.not_eq_true', ← Bool.not_eq_true, solve_domains ht D hd]
  simp only [hD, choice_iff hF, Forced, Extends, Complete]
  constructor
  · intro h x hx
    by_contra hq
    exact h ⟨x, ⟨⟨hx.1.1, hx.2⟩, hq⟩, hx.1.2⟩
  · rintro h ⟨x, ⟨⟨hp, hs⟩, hq⟩, hl⟩
    exact hq (h x ⟨⟨hp, hl⟩, hs⟩)

end AnchoredCycle.Window
