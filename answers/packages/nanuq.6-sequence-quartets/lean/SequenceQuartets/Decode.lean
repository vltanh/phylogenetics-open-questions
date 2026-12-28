module

public import SequenceQuartets.Tolerance
public import SequenceQuartets.Pipeline

@[expose] public section

open Filter Finset
open scoped BigOperators Classical Topology
noncomputable section

namespace SequenceQuartets

open Phylogenetics Phylogenetics.RootedNetwork Phylogenetics.NMSC
open PhyloNetwork PhyloNetwork.Level1 Nanuq

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X}

variable {J : Type*}

variable {r : ℝ} {p : J} {F S : X → X → J → ℝ}

omit [Fintype V] [Fintype E] in
private theorem support_bracket (h : Model N F p none) (ha : Accurate r S F)
    {P : Finset X} (hp : P.card = 2) {c : X} (hc : c ∉ P) :
    (call (required p r) S P c → supports N P c) ∧
      (supports N P c → call (possible p r) S P c) := by
  constructor
  · rintro ⟨a, b, rfl, hr⟩
    have hab : a ≠ b := by intro h; subst b; simp at hp
    simp only [mem_insert, mem_singleton, not_or] at hc
    exact (triple_bracket (h a b c hab (Ne.symm hc.1) (Ne.symm hc.2)) (ha a b) (ha a c) (ha b c)).1 hr
  · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hp
    simp only [mem_insert, mem_singleton, not_or] at hc
    exact fun hs => ⟨a, b, rfl,
      (triple_bracket (h a b c hab (Ne.symm hc.1) (Ne.symm hc.2)) (ha a b) (ha a c) (ha b c)).2 hs⟩

omit [Fintype V] [Fintype E] in
private theorem support_exact (h : Model N F p (some r)) (ha : Accurate r S F)
    {P : Finset X} (hp : P.card = 2) {c : X} (hc : c ∉ P) :
    call (point p r) S P c ↔ supports N P c := by
  constructor
  · rintro ⟨a, b, rfl, hr⟩
    have hab : a ≠ b := by intro h; subst b; simp at hp
    simp only [mem_insert, mem_singleton, not_or] at hc
    exact (triple_exact (h a b c hab (Ne.symm hc.1) (Ne.symm hc.2)) (ha a b) (ha a c) (ha b c)).mp hr
  · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hp
    simp only [mem_insert, mem_singleton, not_or] at hc
    exact fun hs => ⟨a, b, rfl,
      (triple_exact (h a b c hab (Ne.symm hc.1) (Ne.symm hc.2)) (ha a b) (ha a c) (ha b c)).mpr hs⟩

/-- Exact inference on the uniform error event for a separated population. -/
theorem decode (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    (hX : 4 ≤ Fintype.card X) (h : Model N F p (some r)) (ha : Accurate r S F) :
    Recovered hN hX (inference p r S) := by
  exact pipeline hN hBin hLevel hX _ (fun _ hp _ hc => support_exact h ha hp hc)

theorem bracket_to_quartet (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    {L U : Finset X → X → Prop}
    (h : ∀ P : Finset X, P.card = 2 → ∀ c ∉ P,
      (L P c → supports N P c) ∧ (supports N P c → U P c))
    {q : Finset X} (hq : q.card = 4) :
    admissible L U q (networkClass N q) := by
  have low (s : QuartetTree X) : retains L s → GroveDisplays N s := by
    rintro ⟨P, hp, ht⟩
    exact (quartet_display hN hBin hLevel s).mp ⟨P, hp, fun c hc =>
      (h P (s.card_of_mem hp) c (mem_sdiff.mp hc).2).1 (ht c hc)⟩
  have high (s : QuartetTree X) : GroveDisplays N s → retains U s := by
    intro hg
    obtain ⟨P, hp, ht⟩ := (quartet_display hN hBin hLevel s).mpr hg
    exact ⟨P, hp, fun c hc =>
      (h P (s.card_of_mem hp) c (mem_sdiff.mp hc).2).2 (ht c hc)⟩
  by_cases ht : IsTreelike N q
  · obtain ⟨s, hs, hcut⟩ := ht
    have : Nonempty X := by
      obtain ⟨x, _⟩ := card_pos.mp (hq ▸ by decide : 0 < q.card)
      exact ⟨x⟩
    obtain ⟨c⟩ := Nanuq.nonempty_parentChoice hN
    have hg := NoILS.groveDisplays_of_displays hN c
      (displays_displayedSides_of_inducedCutSplit hN c hcut)
    rw [← mem_treesOn.mp hs, networkClass_eq_tree hN hcut]
    exact ⟨mem_treesOn.mpr rfl, high s hg,
      fun t ht hf => unique_cut hN hcut (low t hf) (mem_treesOn.mp ht)⟩
  · obtain ⟨s, hs, hng, _⟩ := exists_not_groveDisplays hN hBin hLevel hq ht
    have ht' : ¬ IsTreelike N s.taxa := by rwa [mem_treesOn.mp hs]
    rw [← mem_treesOn.mp hs, networkClass_eq_cycle hN hBin hLevel ht' hng]
    refine ⟨mem_treesOn.mpr rfl, fun ht => hng (low s ht), fun t hu hne => high t ?_⟩
    by_contra hg
    exact hne (eq_of_not_groveDisplays hN hBin hLevel ht' hng hg (mem_treesOn.mp hu))

/-- The possible topologies include the truth on the uniform error event without a margin. -/
theorem contains (hN : N.IsPhylogenetic) (hBin : N.IsBinary) (hLevel : N.IsLevelOne)
    (h : Model N F p none) (ha : Accurate r S F) {q : Finset X} (hq : q.card = 4) :
    region p r S q (networkClass N q) := by
  exact bracket_to_quartet hN hBin hLevel (fun _ hp _ hc => support_bracket h ha hp hc) hq

end SequenceQuartets
