module
public import CalibratedInduced.Defs
@[expose] public noncomputable section
namespace CalibratedInduced

/-- Taxa a through f attach to consecutive internal vertices numbered from zero. -/
def trueAttachment : Fin 6 → ℕ := ![0,1,0,3,3,2]

def rivalAttachment : Fin 6 → ℕ := ![1,2,0,3,3,0]

/-- The four equally probable masks in order are abce, abdf, adef, cdef. -/
def observed : Fin 4 → Fin 6 → Bool :=
  ![![true,true,true,false,true,false],
    ![true,true,false,true,false,true],
    ![true,false,false,true,true,true],
    ![false,false,true,true,true,true]]

/-- The internal quartet split is induced by the edge after this vertex. -/
def splitAfter : Fin 4 → ℕ := ![0,1,2,2]

def seenCount (p : Fin 6 × Fin 6) : ℕ :=
  ∑ s, if observed s p.1 ∧ observed s p.2 then 1 else 0

def separatedCount (p : Fin 6 × Fin 6) : ℕ :=
  ∑ s, if observed s p.1 ∧ observed s p.2 ∧
    ¬(trueAttachment p.1 ≤ splitAfter s ↔ trueAttachment p.2 ≤ splitAfter s) then 1 else 0

def pooledDistance (p : Fin 6 × Fin 6) : ℝ :=
  (separatedCount p : ℝ) / seenCount p

def unorderedPairs : Finset (Fin 6 × Fin 6) :=
  Finset.univ.filter fun p => p.1 < p.2

def chainWeight (r : Fin 6 → ℕ) (p : Fin 6 × Fin 6) : ℝ :=
  1 / 2 ^ ((r p.1 - r p.2) + (r p.2 - r p.1) + 1)

def chainScore (r : Fin 6 → ℕ) (D : Fin 6 × Fin 6 → ℝ) : ℝ :=
  ∑ p ∈ unorderedPairs, chainWeight r p * D p

end CalibratedInduced
