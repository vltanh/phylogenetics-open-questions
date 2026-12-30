module

public import SplitTest.RefreshDefs
public import SplitTest.BlockDefs

@[expose] public section

noncomputable section
namespace SplitTest
open Finset
open scoped Classical BigOperators

def quartetCuts (b : Bool) : Fin 5 → Slot → Bool :=
  ![fun a => decide (a = (false,false)),fun a => decide (a = (false,true)),
    fun a => decide (a = (true,false)), fun a => decide (a = (true,true)),
    fun a => if b then a.1 else a.2]

def quartetFactors : Fin 5 → ℝ := ![19/20,19/20,19/20,19/20,1/25]

variable (G : Type) [Fintype G] [AddCommGroup G]

def mixture (x : Bool × (Fin 5 → G)) := (1/2) * mutations G quartetFactors x.2

def mixtureScore (x : Bool × (Fin 5 → G)) : Table Slot :=
  scores G (quartetCuts x.1) x.2

end SplitTest
