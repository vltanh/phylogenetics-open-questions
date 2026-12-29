module

public import SoftwiredCounting.PanelDefs

@[expose] public section

namespace SoftwiredCounting

structure Formula (x d c : ℕ) where
  observe : Fin d → Fin x
  clause : Fin c → Fin 3 → Fin x × Bool

variable {x d c : ℕ} (H : Formula x d c)

def Satisfies (a : Fin x → Bool) : Prop :=
  ∀ j, ∃ k, a (H.clause j k).1 = (H.clause j k).2

noncomputable def models : Finset (Fin d → Bool) := by
  classical
  exact (Finset.univ.filter (Satisfies H)).image fun a => a ∘ H.observe

def signedIndex (v : Fin x × Bool) : Fin (x + x) :=
  if v.2 then v.1.castAdd x else v.1.natAdd x

def signedAssignment (a : Fin x → Bool) : Fin (x + x) → Bool :=
  Fin.append a (fun i => !a i)

def clausePort (j : Fin c) : Bool → Bool → Option (Fin (x + x))
  | false, false => none
  | false, true => some (signedIndex (H.clause j 0))
  | true, false => some (signedIndex (H.clause j 1))
  | true, true => some (signedIndex (H.clause j 2))

def panelPort : Fin (x + c) → Bool → Bool → Option (Fin (x + x)) :=
  Fin.append (fun i _ s => some (signedIndex (i,s))) (clausePort H)

def doubledPanel : Panel (x + x) d ((x + c) + (x + c)) where
  label i := (H.observe i).castAdd x
  port := Fin.append (panelPort H) (panelPort H)

end SoftwiredCounting
