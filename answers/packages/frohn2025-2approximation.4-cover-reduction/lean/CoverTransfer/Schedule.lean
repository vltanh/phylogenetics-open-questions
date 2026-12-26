module
public import CoverTransfer.Errors
@[expose] public noncomputable section
namespace CoverTransfer
open Finset
open scoped Classical

variable {V E : Type}

def orderedTrace (occ : V → List (E × Bool)) (f : V → E → Bool → Bool)
    (g : E → Bool → V) (r : E → Bool → List Bool) : Trace V E :=
  ⟨fun v => (occ v).map (fun i => f v i.1 i.2), g,fun e i => f (g e i) e i,r⟩

def missCost (H : E → Finset V) (f : V → E → Bool → Bool) (e : E) (i : Bool) : ℕ :=
  if ∃ v ∈ H e, f v e i = i then 0 else 1

def energy [Fintype V] [Fintype E] (H : E → Finset V) (occ : V → List (E × Bool))
    (f : V → E → Bool → Bool) :=
  let w (v : V) := (occ v).map (fun i => f v i.1 i.2)
  (∑ v, flips (firstState (w v)) (w v)) +
  (∑ e, (missCost H f e false + missCost H f e true))

end CoverTransfer
