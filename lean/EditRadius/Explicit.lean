module

public import EditRadius.Atoms

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem fixed_prepend {W X : Word} {A K : Finset ℕ} {r i k : ℕ}
    {l m s : List Event} {ss : List Slot} {xs : List ℕ}
    (ik : i ≤ k) (kw : k ≤ W.length)
    (hl : legal i A 0 l) (hm : legal k A i m) (hs : legal W.length A k s)
    (labelsOK : ∀ e ∈ m, (false,e.pos) ∈ labels W r K)
    (h : describes W X A K r (l++m) k s ss xs) :
    ∃ vs ys, describes W X A K r l i (m++s) vs ys := by
  induction m generalizing i l with
  | nil =>
    rw [List.append_nil] at h
    exact ⟨ss, xs, describe_earlier h ik hl hs⟩
  | cons e m ih =>
    have full := legal_join ik kw hm hs
    rw [List.cons_append] at full ⊢
    rw [legal] at hm
    obtain ⟨label, labelsTail⟩ := List.forall_mem_cons.mp labelsOK
    have step : i ≤ advance e := hm.1.1.trans (Nat.le_add_right ..)
    have one : legal (advance e) A i [e] := ⟨⟨hm.1.1, le_rfl, hm.1.2.2⟩, trivial⟩
    have pre := legal_join (Nat.zero_le _) step hl one
    obtain ⟨vs, ys, tail⟩ := ih hm.1.2.1 pre hm.2 labelsTail (by simpa using h)
    exact ⟨_, _, describe_atom hl full label tail⟩

end EditRadius
