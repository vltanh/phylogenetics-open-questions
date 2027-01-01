module

public import EditRadius.PeriodSpan
public import EditRadius.Bookends

@[expose] public noncomputable section

namespace EditRadius

open Finset

def replaceAt (W : Word) (i j : ℕ) (s t : List Event) (F : Word) :=
  part W 0 i s ++ F ++ part W j W.length t

private theorem copies_commute (U : Word) (c d : ℕ) :
    copies U c ++ copies U d = copies U d ++ copies U c := by
  rw [copies_append, copies_append, Nat.add_comm c d]

/-- Lemma `lem:relocate`. Shifting an interval between period boundaries moves a power
of the period word across the replacement, which is itself a power of that word. -/
theorem relocate {W : Word} {A : Finset ℕ} {a b p i j k l : ℕ} {s t : List Event}
    (hp : 0 < p) (per : windowPeriod (glyph W) a (b-a) p) (hb : b ≤ W.length)
    (hi : a ≤ i) (hij : i ≤ j) (hj : j ≤ b)
    (hk : a ≤ k) (hkl : k ≤ l) (hl : l ≤ b)
    (zi : (i-a)%p = 0) (zj : (j-a)%p = 0) (zk : (k-a)%p = 0) (zl : (l-a)%p = 0)
    (len : j-i = l-k)
    (hs : legal i A 0 s) (hs' : legal k A 0 s)
    (ht : legal W.length A j t) (ht' : legal W.length A l t) (c : ℕ) :
    replaceAt W i j s t (copies (sl W a (a+p)) c) =
    replaceAt W k l s t (copies (sl W a (a+p)) c) := by
  wlog order : i ≤ k generalizing i j k l
  · exact (this hk hkl hl hi hij hj zk zl zi zj len.symm hs' hs ht' ht (by omega)).symm
  have ends : j ≤ l := by omega
  have gap : l-j = k-i := by omega
  unfold replaceAt
  rw [part_more (Nat.zero_le _) order (hkl.trans (hl.trans hb)) hs,
    part_earlier ends (hl.trans hb) le_rfl ht',
    period_span hp per hb hi order (hkl.trans hl) zi zk,
    period_span hp per hb (hi.trans hij) ends hl zj zl, gap]
  simp only [List.append_assoc]
  rw [← List.append_assoc (copies _ c) (copies _ ((k-i)/p)), copies_commute, List.append_assoc]

end EditRadius
