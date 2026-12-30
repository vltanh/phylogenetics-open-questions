module

public import TripletStar.Weighted

public section
namespace TripletStar

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem supported_if_voter (P : List Tree) (q : Triple) (t : Tree)
    (ho : (binary t).optimal P) (hs : StarDisplays P q) : Displays t q := by
  obtain ⟨F, hf, hq⟩ := hs
  have ht : Valid t := ho.1.1
  have hfull : leaves t = 63 := ho.1.2
  have hm := hf t ht hfull ((binary_optimal P t ht hfull).mp ho)
  exact retained_implies_display t (fun _ => true) hfull q ⟨F, hm, rfl, hq⟩

theorem weighted_star (a b c : Nat) :
    allStar (copies a b c) (0, 2, 1) ↔ voterScore a b c < centerScore a b c := by
  constructor
  · intro h
    apply Nat.lt_of_not_ge
    intro hn
    obtain ⟨t, ht, _, hv⟩ := voter_optimal a b c hn
    exact (panel_facts.2.1 t ht).1
      (supported_if_voter _ _ t hv (allStar_binary _ _ h))
  · intro h
    refine ⟨53, ?_, panel_facts.2.2.2.2.2.2.1⟩
    intro u hu
    exact ((weighted_unique a b c h u hu.1).mp hu 53 (by decide)).mpr ⟨by decide, rfl⟩

theorem weighted_binary_star (a b c : Nat) :
    StarDisplays (copies a b c) (0, 2, 1) ↔ voterScore a b c < centerScore a b c := by
  constructor
  · intro hs
    apply Nat.lt_of_not_ge
    intro hn
    obtain ⟨t, ht, _, hv⟩ := voter_optimal a b c hn
    exact (panel_facts.2.1 t ht).1 (supported_if_voter _ _ t hv hs)
  · exact fun h => allStar_binary _ _ ((weighted_star a b c).mpr h)

theorem active_weights (a b c : Nat) (h : voterScore a b c < centerScore a b c) :
    0 < a ∧ 0 < b ∧ 0 < c := by
  unfold voterScore centerScore at h
  omega

theorem all_failures (a b c : Nat) (hpos : 0 < a + b + c) (q : Triple) (hq : q ∈ validTriples) :
    ((∀ t ∈ copies a b c, ¬ Displays t q) ∧
      (StarDisplays (copies a b c) q ∨ allStar (copies a b c) q)) ↔
      q = (0, 2, 1) ∧ voterScore a b c < centerScore a b c := by
  constructor
  · rintro ⟨hn, hs⟩
    have hs' := hs.elim id (allStar_binary _ _)
    have h : voterScore a b c < centerScore a b c := by
      apply Nat.lt_of_not_ge
      intro hle
      obtain ⟨t, _, hm, hv⟩ := voter_optimal a b c hle
      exact hn _ (hm hpos) (supported_if_voter _ _ _ hv hs')
    refine ⟨?_, h⟩
    have unique : ∀ r ∈ validTriples, Displays center r →
        (∀ t ∈ panel, ¬ Displays t r) → r = (0, 2, 1) := by decide +kernel
    apply unique q hq (supported_if_voter _ _ _ (center_optimal _ _ _ (Nat.le_of_lt h)) hs')
    obtain ⟨ha, hb, hc⟩ := active_weights a b c h
    intro t ht
    apply hn
    simp only [panel, List.mem_cons, List.not_mem_nil, or_false] at ht
    simp only [copies, List.mem_append, List.mem_replicate]
    grind
  · rintro ⟨rfl, h⟩
    exact ⟨fun t ht => (copies_facts _ _ _ t ht).2.2.2.1,
      Or.inr ((weighted_star a b c).mpr h)⟩

theorem gap_radius (P : List Tree) (w v : Tree) (V R : Nat)
    (hfull : (binary v).full) (hv : (binary v).value P = V)
    (hne : ¬ sameClusters (binary v) (binary w))
    (hbound : ∀ u : Candidate, u.full → ¬ sameClusters u (binary w) → u.value P ≤ V) :
    Stable P w R ↔ V + R < (binary w).value P := by
  constructor
  · intro h
    apply Nat.lt_of_not_ge
    intro hle
    classical
    let b := fun u : Candidate => if sameClusters u (binary w) then 0 else R
    refine hne (h b (fun u _ => by unfold b; split <;> omega) _ hfull ?_)
    have hw : sameClusters (binary w) (binary w) := fun _ _ => Iff.rfl
    simp only [b, hw, hne, ite_true, ite_false, hv, Nat.add_zero]
    exact hle
  · intro hg b hb u hu he
    apply Classical.byContradiction
    intro hn
    have hv' := hbound u hu hn
    have hbu := hb u hu
    omega

theorem weighted_stability (a b c R : Nat) :
    Stable (copies a b c) center R ↔ voterScore a b c + R < centerScore a b c := by
  obtain ⟨v, hv, hfull, _, he⟩ := best_voter a b c
  have hne : ¬ sameClusters (binary v) (binary center) := by
    intro h
    have hc := (h 53 (by decide)).mpr ⟨by decide, rfl⟩
    exact (panel_facts.2.1 v hv).1 (retained_implies_display v (fun _ => true) hfull.2 _
      ⟨53, hc.1, hc.2, panel_facts.2.2.2.2.2.2.1⟩)
  rw [gap_radius _ center v _ R hfull he hne (other_bound a b c), center_value]

theorem panel_example :
    DistinctInputs panel ∧ (∀ t ∈ panel, Contradicts t) ∧
    (binary center).optimal panel ∧ (binary center).value panel = 32 ∧
    (∀ u : Candidate, u.full → ¬ sameClusters u (binary center) → u.value panel ≤ 30) ∧
    StarDisplays panel (0, 2, 1) ∧ allStar panel (0, 2, 1) ∧
    (∀ R : Nat, Stable panel center R ↔ R < 2) := by
  refine ⟨panel_facts.1, panel_facts.2.1, center_optimal 1 1 1 (by decide), center_value 1 1 1,
    panel_gap, (weighted_binary_star 1 1 1).mpr (by decide), (weighted_star 1 1 1).mpr (by decide), ?_⟩
  intro R
  change Stable (copies 1 1 1) center R ↔ R < 2
  rw [weighted_stability]
  change 30 + R < 32 ↔ R < 2
  omega

end TripletStar
