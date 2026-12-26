module

public import TransversalRooting.Defs

@[expose] public section

namespace TransversalRooting


private lemma self_zero {m : ℕ} (a : Fin m) : clockwise a a = 0 := by
  simp [clockwise]

private lemma positive_arc {m : ℕ} (a b : Fin m) (hne : a ≠ b) : 0 < clockwise a b := by
  have hd : a.val ≠ b.val := mt Fin.ext hne
  unfold clockwise
  by_cases h : a.val < b.val
  · rw [show b.val + m - a.val = m + (b.val - a.val) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- The hybrid pins down the side of each projected gap. -/
theorem covering_panels_identify_arc {m : ℕ} (_hm : 5 ≤ m)
    (p : Finset (Finset (Fin m))) (hybrid a b : Fin m)
    (hfixed : ∀ panel ∈ p, hybrid ∈ panel)
    (hcover : ∀ vertex, ∃ panel ∈ p, vertex ∈ panel)
    (hsame : ∀ panel ∈ p, sameProjectedArc panel a b) :
    a = b := by
  by_contra h
  obtain ⟨u, hu, ha⟩ := hcover a
  obtain ⟨v, hv, hb⟩ := hcover b
  have hsep : separatesOnClockwiseArc a b hybrid := by
    by_contra hh
    exact (hsame v hv).elim (fun t => t ⟨b, hb, positive_arc a b h, le_rfl⟩)
      (fun t => t ⟨hybrid, hfixed v hv, hh⟩)
  exact (hsame u hu).elim (fun t => t ⟨hybrid, hfixed u hu, hsep⟩)
    (fun t => t ⟨a, ha, by simp [separatesOnClockwiseArc, self_zero]⟩)

private lemma missing_arc {m : ℕ} (hm : 5 ≤ m) (b : Fin m) :
    ∃ a : Fin m, a ≠ b ∧ ∀ x : Fin m, separatesOnClockwiseArc a b x → x = b := by
  by_cases h : b.val = 0
  · let a : Fin m := ⟨m-1, by omega⟩
    have va : a.val = m - 1 := rfl
    refine ⟨a, by omega, ?_⟩
    intro x hx
    have hb : clockwise a b = 1 := by
      unfold clockwise
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    have hn : x ≠ a := by
      rintro rfl
      exact (lt_irrefl 0) (by simpa only [self_zero] using hx.1)
    have hn' : x.val ≠ a.val := mt Fin.ext hn
    have hx' := hx.2.trans hb.le
    unfold clockwise at hx'
    rw [Nat.mod_eq_of_lt (by omega)] at hx'
    omega
  let a : Fin m := ⟨b.val-1, by omega⟩
  have va : a.val = b.val - 1 := rfl
  refine ⟨a, by omega, ?_⟩
  intro x hx
  have hb : clockwise a b = 1 := by
    unfold clockwise
    rw [show b.val + m - a.val = m + 1 by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hx' := hx.2.trans hb.le
  have hp := hx.1
  unfold clockwise at hx' hp
  by_cases g : x.val < a.val
  · rw [Nat.mod_eq_of_lt (by omega)] at hx'
    omega
  rw [show x.val + m - a.val = m + (x.val - a.val) by omega, Nat.add_mod_left,
    Nat.mod_eq_of_lt (by omega)] at hx' hp
  omega

/-- A fixed family distinguishing all cycle edges must cover each ordinary vertex. -/
theorem fixed_lower {m : ℕ} (hm : 5 ≤ m) (p : Finset (Finset (Fin m)))
    (hybrid : Fin m) (hfixed : ∀ panel ∈ p, hybrid ∈ panel)
    (hsize : ∀ panel ∈ p, panel.card ≤ 5)
    (hsep : ∀ a b, (∀ panel ∈ p, sameProjectedArc panel a b) → a = b) :
    m - 1 ≤ 4 * p.card := by
  have hc : (Finset.univ.erase hybrid) ⊆ p.biUnion (fun u => u.erase hybrid) := by
    intro x hx
    obtain ⟨a, hax, he⟩ := missing_arc hm x
    have hcov : ∃ u ∈ p, x ∈ u := by
      by_contra hn
      apply hax
      apply hsep a x
      intro u hu
      left
      rintro ⟨v, hv, hs⟩
      exact hn ⟨u, hu, he v hs ▸ hv⟩
    obtain ⟨u, hu, hv⟩ := hcov
    exact Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, hv⟩⟩
  calc
    _ = (Finset.univ.erase hybrid).card := by simp
    _ ≤ _ := Finset.card_le_card hc
    _ ≤ ∑ u ∈ p, (u.erase hybrid).card := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ p, 4 := Finset.sum_le_sum fun u hu => by
      rw [Finset.card_erase_of_mem (hfixed u hu)]
      have := hsize u hu
      omega
    _ = _ := by simp [Nat.mul_comm]

/-- Padded transcripts of cycle-root replies have alphabet size five. -/
theorem adaptive_lower {m q : ℕ} (code : Fin m → Fin q → Fin 5)
    (hinj : Function.Injective code) : m ≤ 5^q := by
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective code hinj

end TransversalRooting
