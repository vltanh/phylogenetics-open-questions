module
public import CamusQuartetStop.Defs
@[expose] public noncomputable section
namespace CamusQuartetStop
open Finset
open scoped Classical

def supported : Finset Split :=
  {⟨0, 7, 1, 2⟩, ⟨0, 7, 5, 6⟩, ⟨2, 4, 3, 5⟩}

def supportedGain (e : Addition) : Finset Split :=
  supported.filter (fun q => displayed (switchedParent e) q ∧ ¬ displayed caterpillarParent q)

def supportedEdges : Finset Addition :=
  Finset.univ.filter (fun e => legal e ∧ (supportedGain e).Nonempty)

end CamusQuartetStop
