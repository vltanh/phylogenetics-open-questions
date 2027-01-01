module

public import EditRadius.PeriodSpan
public import EditRadius.Bookends

@[expose] public noncomputable section

namespace EditRadius

open Finset

def replaceAt (W : Word) (i j : ℕ) (s t : List Event) (F : Word) :=
  part W 0 i s ++ F ++ part W j W.length t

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
  sorry

end EditRadius
