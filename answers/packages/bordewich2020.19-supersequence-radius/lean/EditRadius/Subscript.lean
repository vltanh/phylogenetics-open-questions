module

public import EditRadius.Bookends

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem legal_sublist {i j : ℕ} {s t : List Event} {A : Finset ℕ}
    (sub : s.Sublist t) (ht : legal j A i t) : legal j A i s := by
  obtain ⟨ok, ordered⟩ := legal_iff.mp ht
  exact legal_iff.mpr ⟨fun e he => ok e (sub.subset he), ordered.sublist sub⟩

/-- Omitting the first event restores the anchor letters it consumed.
The surrounding prefix and suffix agree in the two outputs. -/
private theorem skip_first {W : Word} {i j : ℕ} {a : Event} {t : List Event} {A : Finset ℕ}
    (hj : j ≤ W.length) (ht : legal j A i (a::t)) :
    lev (part W i j t) (part W i j (a::t)) ≤ 1 := by
  rw [part_cons hj ht]
  rw [legal] at ht
  have start := ht.1.1
  have stop := ht.1.2.1
  have step : a.pos ≤ advance a := Nat.le_add_right _ _
  have one : legal (advance a) A a.pos [a] :=
    ⟨⟨le_rfl, le_rfl, ht.1.2.2⟩, trivial⟩
  have column : Path 1 (sl W a.pos (advance a)) a.emit.toList := by
    have path := part_path step (stop.trans hj) one
    rw [part_cons (stop.trans hj) one] at path
    simpa [part, write, sl, List.drop_take] using path
  rw [part_earlier (start.trans step) stop hj ht.2, ← sl_join W start step]
  exact (lev_iff ..).mpr (((Path.refl _ 0).append column).append (Path.refl _ 0))

/-- **Lemma 2** (`lem:script`). The number of omitted events bounds the distance between the outputs of a script and its sublist. -/
theorem subscript {W : Word} {i j : ℕ} {s t : List Event} {A : Finset ℕ}
    (hi : i ≤ j) (hj : j ≤ W.length) (sub : s.Sublist t) (ht : legal j A i t) :
    lev (part W i j s) (part W i j t) + s.length ≤ t.length := by
  induction sub generalizing i with
  | slnil => exact (lev_iff ..).mpr (Path.refl _ 0)
  | @cons s t a _ ih =>
    have step := skip_first hj ht
    have rest := ih hi (legal_sublist (List.sublist_cons_self a t) ht)
    have := lev_triangle (part W i j s) (part W i j t) (part W i j (a::t))
    rw [List.length_cons]
    omega
  | @cons_cons s t a sub ih =>
    have hs := legal_sublist (sub.cons_cons a) ht
    rw [part_cons hj hs, part_cons hj ht, List.length_cons, List.length_cons]
    rw [legal] at ht
    have rest := ih ht.1.2.1 ht.2
    let pre := sl W i a.pos ++ a.emit.toList
    have zero : lev pre pre ≤ 0 := (lev_iff ..).mpr (Path.refl _ 0)
    have joined := lev_append pre pre (part W (advance a) j s) (part W (advance a) j t)
    unfold pre at joined zero
    omega

theorem sub_cost {W : Word} {s t : List Event} {A : Finset ℕ}
    (sub : s.Sublist t) (ht : legal W.length A 0 t) :
    lev (write 0 W s) (write 0 W t) + s.length ≤ t.length := by
  simpa only [part, sl, List.take_length, List.drop_zero] using
    subscript (W:=W) (Nat.zero_le _) le_rfl sub ht

/-- **Lemma 2** (`lem:script`). Any subscript of a shortest script is shortest for its own output. -/
theorem sub_opt {W : Word} {s t : List Event} {A : Finset ℕ}
    (sub : s.Sublist t) (ht : legal W.length A 0 t)
    (opt : t.length = lev W (write 0 W t)) : s.length = lev W (write 0 W s) := by
  have hs := legal_sublist sub ht
  have sound := (lev_iff ..).mpr (legal_sound W 0 A s (by simpa using hs)).1
  have := sub_cost sub ht
  have := lev_triangle W (write 0 W s) (write 0 W t)
  omega

end EditRadius
