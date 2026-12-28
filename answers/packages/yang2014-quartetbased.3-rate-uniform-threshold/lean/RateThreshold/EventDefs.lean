module

public import RateThreshold.HighDefs

@[expose] public section
namespace RateThreshold
noncomputable section

def columnA : Fin 5 → Base := ![0,0,1,2,1]
def columnB : Fin 5 → Base := ![0,0,1,2,2]

def indicator (s : Fin 5 → Base) (a b c d : Fin 5) : ℝ :=
  if s a = s b ∧ s c = s d ∧ s a ≠ s c then 1 else 0

def witnessQ (a b c d : Fin 5) : ℝ :=
  (indicator columnA a b c d + indicator columnB a b c d) / 2

def triples : Fin 6 → Fin 3 → Fin 5 :=
  ![![2,3,4],![2,4,3],![3,2,4],![3,4,2],![4,2,3],![4,3,2]]

def witnessFive (i : Fin 6) : Fin 5 → ℝ :=
  let j := triples i 0
  let k := triples i 1
  let l := triples i 2
  ![witnessQ 0 1 j k, witnessQ j k l 0, witnessQ l 0 1 j,
    witnessQ 1 j k l, witnessQ k l 0 1]

def columnMean (R : Fin 4 → Fin 3 → ℝ) (f : Fin 4 → Fin 3) : ℝ :=
  (∑ i, R i (f i)) / 4

def quartetMean (R : Fin 4 → Fin 3 → ℝ) : ℝ :=
  (∑ i, Finset.univ.inf' Finset.univ_nonempty (R i)) / 4

end
end RateThreshold
