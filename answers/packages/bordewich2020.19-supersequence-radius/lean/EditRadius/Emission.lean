module

public import EditRadius.Bookends

@[expose] public noncomputable section

namespace EditRadius

open Finset

def repaint (e f : Event) : Event := {e with emit := f.emit}

private theorem split_event {L : ℕ} {A : Finset ℕ} {l u : List Event} {e : Event}
    (hs : legal L A 0 (l++[e]++u)) :
    legal e.pos A 0 l ∧ eventOK L A 0 e ∧ legal L A (advance e) u := by
  obtain ⟨lm, hu, right⟩ := legal_split.mp hs
  obtain ⟨hl, he, left⟩ := legal_split.mp lm
  refine ⟨legal_restrict hl ?_, (legal_iff.mp he).1 e List.mem_cons_self, legal_restrict hu ?_⟩
  · exact fun a ha => ⟨Nat.zero_le _, left a ha e List.mem_cons_self⟩
  · have mem : e ∈ l ++ [e] := List.mem_append_right l List.mem_cons_self
    exact fun a ha => ⟨right e mem a ha, ((legal_iff.mp hu).1 a ha).2.1⟩

theorem repaint_legal {L : ℕ} {A : Finset ℕ} {l u : List Event} {e f : Event}
    (hs : legal L A 0 (l++[e]++u)) (hf : ∀ c ∈ f.emit, c ∈ A)
    (bits : e.emit.isSome = f.emit.isSome) :
    legal L A 0 (l++[repaint e f]++u) := by
  obtain ⟨hl, he, hu⟩ := split_event hs
  have step : e.pos ≤ advance e := Nat.le_add_right _ _
  have emit : e.emit ≠ none → f.emit ≠ none := by
    rw [← Option.isSome_iff_ne_none, ← Option.isSome_iff_ne_none, bits]
    exact id
  have hm : legal (advance e) A e.pos [repaint e f] :=
    ⟨⟨le_rfl, le_rfl, he.2.2.1.imp_right emit, hf⟩, trivial⟩
  exact legal_join (Nat.zero_le _) he.2.1 (legal_join (Nat.zero_le _) step hl hm) hu

theorem output_emit {W : Word} {A : Finset ℕ} {l u : List Event} {e : Event}
    (hs : legal W.length A 0 (l++[e]++u)) :
    write 0 W (l++[e]++u) = part W 0 e.pos l ++ e.emit.toList ++
      part W (advance e) W.length u ∧
    (part W 0 e.pos l).length ≤ e.pos+l.length ∧
    e.pos ≤ (part W 0 e.pos l).length+l.length := by
  obtain ⟨hl, he, hu⟩ := split_event hs
  have step : e.pos ≤ advance e := Nat.le_add_right _ _
  have hm : legal (advance e) A e.pos [e] := ⟨⟨le_rfl, le_rfl, he.2.2⟩, trivial⟩
  have single : part W e.pos (advance e) [e] = e.emit.toList := by
    rw [part_cons he.2.1 hm]
    simp [part, write, sl]
  have band := spot_band le_rfl (step.trans he.2.1) hl
  rw [spot_len le_rfl (step.trans he.2.1) hl] at band
  exact ⟨by rw [output_three step he.2.1 hl hm hu, single], band.2, band.1⟩

end EditRadius
