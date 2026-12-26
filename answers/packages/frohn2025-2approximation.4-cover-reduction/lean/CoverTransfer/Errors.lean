module
public import CoverTransfer.PortDefs
@[expose] public noncomputable section
namespace CoverTransfer
open Finset
open scoped Classical

variable {V E : Type}

def conflict (H : E → Finset V) (f : V → Bool) (e : E) : ℕ :=
  if ∀ i, ∃ v ∈ H e, f v = i then 0 else 1

def losses [Fintype E] (H : E → Finset V) (f : V → Bool) :=
  ∑ e, conflict H f e

def incidence [Fintype E] (H : E → Finset V) (v : V) : ℕ :=
  ∑ e, if v ∈ H e then 1 else 0

def changes (T : Trace V E) (v : V) :=
  flips (firstState (T.word v)) (T.word v)

def toll (T : Trace V E) (e : E) :=
  path (T.start e false) (T.route e false) false +
    path (T.start e true) (T.route e true) true

end CoverTransfer
