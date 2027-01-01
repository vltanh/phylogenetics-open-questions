module

public import EditRadius.Span

@[expose] public noncomputable section

namespace EditRadius

open Finset

/-- Lemma `lem:origins`. A copied letter's position differs from its anchor coordinate
by at most the script length, with the output indexed from the slice start. -/
theorem output_origin {W : Word} {i j t c : ℕ} {A : Finset ℕ} {s : List Event}
    (hi : i ≤ j) (hj : j ≤ W.length) (hs : legal j A i s)
    (hit : (part W i j s)[t]? = some c) :
    (∃ e ∈ s, e.emit = some c) ∨
    ∃ u, W[u]? = some c ∧ u ≤ i+t+s.length ∧ i+t ≤ u+s.length := by
  induction s generalizing i t with
  | nil =>
    change (sl W i j)[t]? = some c at hit
    obtain ⟨ht, _⟩ := List.getElem?_eq_some_iff.mp hit
    rw [sl_length hj] at ht
    rw [sl_at (by omega)] at hit
    exact .inr ⟨i+t, hit, le_rfl, le_rfl⟩
  | cons e s ih =>
    rw [part_cons hj hs, List.append_assoc] at hit
    rw [legal] at hs
    have pos := hs.1.1
    have hw : e.pos ≤ W.length := (Nat.le_add_right _ _).trans (hs.1.2.1.trans hj)
    have len := sl_length (i:=i) hw
    rcases lt_or_ge t (sl W i e.pos).length with pre | post
    · rw [List.getElem?_append_left pre, sl_at (by omega)] at hit
      exact .inr ⟨i+t, hit, Nat.le_add_right _ _, Nat.le_add_right _ _⟩
    rw [List.getElem?_append_right post] at hit
    rcases lt_or_ge (t - (sl W i e.pos).length) e.emit.toList.length with emit | rest
    · rw [List.getElem?_append_left emit] at hit
      exact .inl ⟨e, List.mem_cons_self, Option.mem_toList.mp (List.mem_of_getElem? hit)⟩
    rw [List.getElem?_append_right rest] at hit
    rcases ih hs.1.2.1 hs.2 hit with ⟨f, hf, he⟩ | ⟨u, hu, low, high⟩
    · exact .inl ⟨f, List.mem_cons_of_mem _ hf, he⟩
    · have read := Bool.toNat_le e.read
      have emitted : e.emit.toList.length ≤ 1 := by cases e.emit <;> simp
      unfold advance at low high
      rw [List.length_cons]
      exact .inr ⟨u, hu, by omega, by omega⟩

theorem from_script {W : Word} {t c : ℕ} {A : Finset ℕ} {s : List Event}
    (hs : legal W.length A 0 s) (hit : (write 0 W s)[t]? = some c) :
    (∃ e ∈ s, e.emit = some c) ∨
    ∃ u, W[u]? = some c ∧ u ≤ t+s.length ∧ t ≤ u+s.length := by
  have h : (part W 0 W.length s)[t]? = some c := by simpa [part, sl] using hit
  simpa only [Nat.zero_add] using output_origin (Nat.zero_le _) le_rfl hs h

end EditRadius
