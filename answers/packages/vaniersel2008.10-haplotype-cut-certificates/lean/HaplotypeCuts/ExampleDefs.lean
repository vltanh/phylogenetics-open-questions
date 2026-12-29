module

public import HaplotypeCuts.Defs
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

namespace HaplotypeCuts

def exampleH : Fin 5 → Haplotype (Fin 4) :=
  ![![false, false, false, false], ![true, false, false, false],
    ![false, true, false, false], ![false, false, true, false],
    ![false, false, false, true]]

def exampleG : Fin 6 → Genotype (Fin 4) :=
  ![![2, 0, 0, 0], ![0, 2, 0, 0], ![2, 2, 0, 0],
    ![0, 0, 2, 0], ![0, 0, 0, 2], ![0, 0, 2, 2]]

def exampleA : Fin 6 → Fin 5 := ![0, 0, 1, 0, 0, 3]
def exampleB : Fin 6 → Fin 5 := ![1, 2, 2, 3, 4, 4]

def squareH : Fin 4 → Haplotype (Fin 2) :=
  ![![false, false], ![false, true], ![true, false], ![true, true]]

def squareG : Fin 4 → Genotype (Fin 2) :=
  ![![0, 2], ![1, 2], ![2, 0], ![2, 1]]

def squareA : Fin 4 → Fin 4 := ![0, 2, 0, 1]
def squareB : Fin 4 → Fin 4 := ![1, 3, 2, 3]

end HaplotypeCuts
