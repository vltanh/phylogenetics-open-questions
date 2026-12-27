module

public import SparsePPS.LawDefs

open scoped Classical

@[expose] public noncomputable section

namespace SparsePPS

def mergedFull (q i j : ℕ) : ℚ :=
  if i = q ∧ j = q then 1 else if i + j = q then 1 / (q.choose i : ℚ) else 0

def massFull (q : ℕ) (P : FiniteLaw) :=
  mean P (fun i => if i = q then 1 else 0)

inductive SizeLaw {q : ℕ} : Tree q → FiniteLaw → Prop
  | tip {P : FiniteLaw} (a : Fin q) (h : ∀ i ∈ P.support, i = 1) : SizeLaw (.tip a) P
  | stem {t P} (h : SizeLaw t P) : SizeLaw (.stem t) P
  | fork {l r L R} {P : FiniteLaw} (h : SizeLaw l L) (g : SizeLaw r R)
      (hs : ∀ i ∈ P.support, 0 < i ∧ i ≤ q)
      (hm : massFull q P = mean L (fun i => mean R (mergedFull q i))) :
      SizeLaw (.fork l r) P

def separates (q i : ℕ) := 2*(i : ℚ)*(q-i : ℚ)/((q : ℚ)*(q-1 : ℚ))

end SparsePPS
