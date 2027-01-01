module

public import EditRadius.Distance

@[expose] public noncomputable section

namespace EditRadius

open Finset

private theorem split_legal {W : Word} {i : ℕ} {A : Finset ℕ} {a : Event} {s : List Event}
    (h : legal (i+W.length) A i (a::s)) :
    eventOK (i+W.length) A i a ∧
    legal (advance a + (W.drop (advance a-i)).length) A (advance a) s := by
  rw [legal] at h
  refine ⟨h.1, ?_⟩
  have hi : i ≤ advance a := h.1.1.trans (Nat.le_add_right _ _)
  have := h.1.2.1
  rw [List.length_drop, show advance a + (W.length - (advance a-i)) = i+W.length by omega]
  exact h.2

private theorem event_path {W Y : Word} {i n : ℕ} {A : Finset ℕ} {a : Event}
    (ha : eventOK (i+W.length) A i a)
    (tail : Path n (W.drop (advance a-i)) Y) :
    Path (n+1) W (W.take (a.pos-i) ++ a.emit.toList ++ Y) := by
  suffices rest : Path (n+1) (W.drop (a.pos-i)) (a.emit.toList ++ Y) by
    simpa [List.append_assoc] using (Path.refl (W.take (a.pos-i)) 0).append rest
  cases hr : a.read with
  | false =>
    have he := ha.2.2.1.resolve_left (by simp [hr])
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp he
    simpa [hb, advance, hr] using tail.add b
  | true =>
    have hi := ha.1
    have hend := ha.2.1
    simp [advance, hr] at hend
    have hpos : 0 < (W.drop (a.pos-i)).length := by rw [List.length_drop]; omega
    obtain ⟨b, u, hu⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hpos)
    have hstep : advance a - i = a.pos-i + 1 := by simp [advance, hr]; omega
    rw [hstep, ← List.drop_drop, hu] at tail
    rw [hu]
    cases a.emit with
    | none => exact tail.drop b
    | some c => exact tail.pair (i:=1) (.inr le_rfl)

/-- **Lemma 2** (`lem:script`). A legal script gives an alignment within its length and preserves alphabet membership. -/
theorem legal_sound (W : Word) (i : ℕ) (A : Finset ℕ) (s : List Event)
    (h : legal (i+W.length) A i s) :
    Path s.length W (write i W s) ∧
    (inside A W → inside A (write i W s)) := by
  induction s generalizing W i with
  | nil => exact ⟨Path.refl W 0, id⟩
  | cons a s ih =>
    obtain ⟨ha, hs⟩ := split_legal h
    obtain ⟨path, alphabet⟩ := ih _ _ hs
    rw [write]
    refine ⟨event_path ha path, ?_⟩
    intro hw c hc
    rcases List.mem_append.mp hc with hprefix | htail
    · rcases List.mem_append.mp hprefix with hcopy | hemit
      · exact hw c (List.mem_of_mem_take hcopy)
      · exact ha.2.2.2 c (Option.mem_toList.mp hemit)
    · exact alphabet (fun b hb => hw b (List.mem_of_mem_drop hb)) c htail

/-- Starting one letter earlier copies that letter before executing the same events. -/
private theorem copy_head {L i : ℕ} {A : Finset ℕ} {s : List Event}
    (h : legal L A (i+1) s) (b : ℕ) (W : Word) :
    legal L A i s ∧ write i (b::W) s = b :: write (i+1) W s := by
  cases s with
  | nil => simp [legal, write]
  | cons a s =>
    rw [legal] at h ⊢
    have hi := h.1.1
    have hend : i+1 ≤ advance a := hi.trans (Nat.le_add_right _ _)
    refine ⟨⟨⟨by omega, h.1.2⟩, h.2⟩, ?_⟩
    rw [write, write, show a.pos-i = a.pos-(i+1)+1 by omega,
      show advance a-i = advance a-(i+1)+1 by omega]
    rfl

private theorem record_path {W X : Word} {n : ℕ} {A : Finset ℕ}
    (path : Path n W X) (i : ℕ) (ha : inside A X) :
    ∃ s, legal (i+W.length) A i s ∧ write i W s = X ∧ s.length ≤ n := by
  induction path generalizing i with
  | nil => exact ⟨[], by simp [legal, write]⟩
  | @drop n W X b _ ih =>
    obtain ⟨s, hs, hw, hn⟩ := ih (i+1) ha
    refine ⟨⟨i, true, none⟩::s, ?_, ?_, Nat.succ_le_succ hn⟩
    · rw [show i+(b::W).length = i+1+W.length by rw [List.length_cons]; omega]
      simp [legal, eventOK, advance, hs]
    · simp [write, advance, hw]
  | @add n W X c _ ih =>
    have hc := ha c (by simp)
    obtain ⟨s, hs, hw, hn⟩ := ih i (fun x hx => ha x (List.mem_cons_of_mem _ hx))
    refine ⟨⟨i, false, some c⟩::s, ?_, ?_, Nat.succ_le_succ hn⟩
    · simp [legal, eventOK, advance, hs, hc]
    · simp [write, advance, hw]
  | @pair n k W X b c cost _ ih =>
    have hc := ha c (by simp)
    obtain ⟨s, hs, hw, hn⟩ := ih (i+1) (fun x hx => ha x (List.mem_cons_of_mem _ hx))
    rw [show i+(b::W).length = i+1+W.length by rw [List.length_cons]; omega]
    by_cases eq : b = c
    · obtain ⟨hlegal, hcopy⟩ := copy_head hs b W
      exact ⟨s, hlegal, by rw [hcopy, hw, eq], by omega⟩
    · have := cost.resolve_left eq
      refine ⟨⟨i, true, some c⟩::s, ?_, ?_, by rw [List.length_cons]; omega⟩
      · simp [legal, eventOK, advance, hs, hc]
      · simp [write, advance, hw]

/-- **Lemma 2** (`lem:script`). A shortest legal script exists for every output in the alphabet. -/
theorem legal_complete (W X : Word) (i : ℕ) (A : Finset ℕ) (ha : inside A X) :
    ∃ s, legal (i+W.length) A i s ∧ write i W s = X ∧ s.length = lev W X := by
  obtain ⟨s, hs, hw, hn⟩ := record_path ((lev_iff W X _).mp le_rfl) i ha
  refine ⟨s, hs, hw, hn.antisymm ?_⟩
  have path := (legal_sound W i A s hs).1
  rw [hw] at path
  exact (lev_iff ..).mpr path

/-- **Lemma 2** (`lem:script`). Output length from the read and emission counts. -/
theorem census_length (W : Word) (i : ℕ) (A : Finset ℕ) (s : List Event)
    (h : legal (i+W.length) A i s) :
    (write i W s).length + (s.filter Event.read).length =
      W.length + (s.filter fun a => a.emit.isSome).length := by
  induction s generalizing W i with
  | nil => simp [write]
  | cons a s ih =>
    obtain ⟨ha, hs⟩ := split_legal h
    have ht := ih _ _ hs
    have hi := ha.1
    have hend := ha.2.1
    rw [write]
    cases hr : a.read <;> cases he : a.emit <;>
      simp [advance, hr, he] at ht hend ⊢ <;> omega

end EditRadius
