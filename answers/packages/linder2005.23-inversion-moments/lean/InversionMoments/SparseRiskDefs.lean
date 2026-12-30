module

public import InversionMoments.SparseDefs

open scoped Classical

@[expose] public section

namespace InversionMoments

def marks {m n L : ℕ} (x : Fin m → Fin n) (y : Fin m → Fin L) : History n L :=
  List.ofFn fun i => (x i,y i)

noncomputable def errorByCount (n L m : ℕ) (mu : ℝ)
    (w d : (Fin m → Fin n) → (Fin m → Fin L) → ℝ) : ℝ :=
  (∑ x, ∑ y, w x y * |d x y / Real.log n - mu|) / (n : ℝ)^m

end InversionMoments
