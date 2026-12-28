module

public import AnchoredCycle.Windows

@[expose] public section

namespace AnchoredCycle.Window

open Finset
variable {α : Type*} [LinearOrder α] {U Y p : Finset α} {F : Finset (Qnet α)}
  {x : Finset α → Qnet α}

@[simp] theorem mem_panels : p ∈ panels Y ↔ p ∈ Y.powersetCard 4 := by
  constructor
  · intro hp
    obtain ⟨l, h, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hs, hc⟩ := List.mem_sublistsLen.mp h
    refine mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro a ha
      exact (mem_sort _).mp (hs.subset (List.mem_toFinset.mp ha))
    · rw [List.toFinset_card_of_nodup ((Y.sort_nodup _).sublist hs), hc]
  · intro h
    obtain ⟨hp, hc⟩ := mem_powersetCard.mp h
    let l := (Y.sort (· ≤ ·)).filter fun a => a ∈ p
    have hs : l.toFinset = p := by
      ext a
      simp [l]
      exact fun ha => hp ha
    refine List.mem_map.mpr ⟨l, List.mem_sublistsLen.mpr ⟨List.filter_sublist, ?_⟩, hs⟩
    have hn : l.Nodup := (Y.sort_nodup _).sublist List.filter_sublist
    rw [← List.toFinset_card_of_nodup hn, hs, hc]

/-- `lem:choices` Each four-set has a list of fifteen candidates. -/
theorem deck_length (hp : p.card = 4) : (options p).length = 15 := by
  have hl : (p.sort (· ≤ ·)).length = 4 := by rw [length_sort, hp]
  obtain ⟨a,b,c,d,hs⟩ := List.length_eq_four.mp hl
  unfold options
  rw [hs]
  rfl

/-- `lem:choices` Every candidate has the specified support. -/
theorem option_support {q : Qnet α} (hq : q ∈ options p) : support q = p := by
  unfold options at hq
  split at hq
  case h_1 a b c d hs =>
    have he : p = {a,b,c,d} := by
      ext x
      rw [← mem_sort (· ≤ ·), hs]
      simp
    rw [he]
    simp [deck, cuts] at hq
    rcases hq with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      subst q <;> simp only [cut_support, cycle_support] <;>
      ext x <;> simp only [mem_insert, mem_singleton] <;> tauto
  · simp at hq

theorem rows_valid (h : ∀ p ∈ U.powersetCard 4, x p ∈ options p) :
    Valid U (rows U x) := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
  rwa [option_support (h p hp)]

/-- `lem:choices` Restricting to the smaller set selects its rows. -/
theorem rows_restrict (h : ∀ p ∈ U.powersetCard 4, x p ∈ options p) (hy : Y ⊆ U) :
    restrictTo Y (rows U x) = rows Y x := by
  ext q
  constructor
  · intro hq
    obtain ⟨hq, hs⟩ := mem_restrict.mp hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    rw [option_support (h _ hp)] at hs
    exact mem_image.mpr ⟨p, mem_powersetCard.mpr ⟨hs, (mem_powersetCard.mp hp).2⟩, rfl⟩
  · intro hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    have hu := powersetCard_mono hy hp
    refine mem_restrict.mpr ⟨mem_image.mpr ⟨p, hu, rfl⟩, ?_⟩
    rw [option_support (h p hu)]
    exact (mem_powersetCard.mp hp).1

/-- `lem:choices` Filtering domains enforces every observation. -/
theorem choice_iff (hF : Valid U F) :
    (∀ p ∈ U.powersetCard 4, x p ∈ Choice F p) ↔
    (∀ p ∈ U.powersetCard 4, x p ∈ options p) ∧ F ⊆ rows U x := by
  simp only [Choice, List.mem_filter, decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨fun p hp => (h _ hp).1, ?_⟩
    intro q hq
    exact mem_image.mpr ⟨support q, hF _ hq, ((h _ (hF _ hq)).2 q hq rfl).symm⟩
  · rintro ⟨h, hs⟩ p hp
    refine ⟨h _ hp, ?_⟩
    rintro q hq rfl
    obtain ⟨v, hv, rfl⟩ := mem_image.mp (hs hq)
    rw [option_support (h _ hv)]

end AnchoredCycle.Window
