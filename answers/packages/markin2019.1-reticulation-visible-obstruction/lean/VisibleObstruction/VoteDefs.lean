module
public import VisibleObstruction.OrchardDefs

@[expose] public noncomputable section
namespace VisibleObstruction

def votes {m l k : ℕ} (Q : Fin m → Clades l) (s : Fin m → Switch k)
    (u : Switch k) (C : Finset (Fin l)) (b : Bool) : ℕ :=
  ∑ i, if s i = u ∧ decide (C ∈ Q i) = b then 1 else 0

def majority {m l k : ℕ} (Q : Fin m → Clades l) (s : Fin m → Switch k)
    (u : Switch k) : Clades l :=
  Finset.univ.filter fun C => votes Q s u C false < votes Q s u C true

def relaxedError {m l k : ℕ} (Q : Fin m → Clades l) (s : Fin m → Switch k) : ℕ :=
  ∑ u, ∑ C, min (votes Q s u C true) (votes Q s u C false)

def misses {m l k : ℕ} (Q : Fin m → Clades l) (s : Fin m → Switch k)
    (F : Switch k → Clades l) : ℕ :=
  ∑ i, ∑ C : Finset (Fin l), if (∀ j, C ∈ Q j) ∧ C ∉ F (s i) then 1 else 0

def bestBound {m l : ℕ} (Q : Fin m → Clades l) (k : ℕ) :=
  (Finset.univ : Finset (Fin m → Switch k)).inf' Finset.univ_nonempty (relaxedError Q)

end VisibleObstruction
