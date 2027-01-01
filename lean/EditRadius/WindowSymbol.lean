module

public import EditRadius.RoundBox

@[expose] public noncomputable section

namespace EditRadius

open Finset

def windowsAgree (W : Word) (r i j : ℕ) :=
  ∀ d ≤ 2*D r, D r ≤ i+d → D r ≤ j+d ∧ W[i+d-D r]? = W[j+d-D r]?

theorem near_agree {W : Word} {r u c : ℕ} {e f : Event}
    (hn : nearLetter r W e = nearLetter r W f)
    (hw : windowsAgree W r e.pos f.pos) (he : e.emit = some c)
    (hu : W[u]? = some c) (h1 : u ≤ e.pos+D r) (h2 : e.pos ≤ u+D r) :
    f.emit = some c := by
  let valid (a : Event) (d : ℕ) :=
    decide (D r ≤ a.pos+d ∧ W[a.pos+d-D r]? = a.emit ∧ a.emit ≠ none)
  let offset (a : Event) := (List.range (2*D r+1)).find? (valid a)
  have found : (offset e).isSome := by
    refine List.find?_isSome.mpr ⟨u+D r-e.pos, List.mem_range.mpr (by omega), ?_⟩
    unfold valid
    rw [Nat.add_sub_of_le h2, Nat.add_sub_cancel, hu, he]
    simp
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp found
  have small := List.mem_range.mp (List.mem_of_find?_eq_some hd)
  have other : offset f = some d := by
    change (offset e).getD (2*D r+1) = (offset f).getD (2*D r+1) at hn
    rw [hd] at hn
    cases hf : offset f with
    | none =>
      simp [hf] at hn
      omega
    | some z =>
      simp [hf] at hn
      rw [hn]
  have hit {a : Event} (eq : offset a = some d) :
      D r ≤ a.pos+d ∧ W[a.pos+d-D r]? = a.emit := by
    have ok := List.find?_some eq
    unfold valid at ok
    obtain ⟨lo, letter, _⟩ := of_decide_eq_true ok
    exact ⟨lo, letter⟩
  obtain ⟨lo, left⟩ := hit hd
  have right := (hit other).2
  rw [← right, ← (hw d (Nat.le_of_lt_succ small) lo).2, left, he]

theorem period_windows {W : Word} {r a b p i j : ℕ}
    (hp : p ∈ shortPeriods W r a b) (hb : b ≤ W.length)
    (hi : a+3*H r < i) (hii : i+3*H r < b) (hj : a+3*H r < j) (hjj : j+3*H r < b)
    (same : (i-a)%p = (j-a)%p) : windowsAgree W r i j := by
  intro d hd _
  have := big_margin r
  refine ⟨by omega, period_letter hp.1 hp.2.2 hb (by omega) (by omega) (by omega) (by omega) ?_⟩
  rw [show i+d-D r-a = i-a+d-D r by omega, show j+d-D r-a = j-a+d-D r by omega]
  exact Nat.ModEq.sub_right (by omega) (by omega) (Nat.ModEq.add_right d same)

end EditRadius
