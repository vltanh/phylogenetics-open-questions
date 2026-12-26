import OPR.ChallengeDefs.Defs

namespace OPR

def change (a b : Bool) : Nat := if a = b then 0 else 1

inductive Extension : BTree Bool → Type where
  | leaf (b : Bool) : Extension (.leaf b)
  | fork {l r : BTree Bool} (b : Bool) : Extension l → Extension r →
      Extension (.fork l r)

namespace Extension

def root : {t : BTree Bool} → Extension t → Bool
  | _, .leaf b => b
  | _, .fork b _ _ => b

def cost : {t : BTree Bool} → Extension t → Nat
  | _, .leaf _ => 0
  | _, .fork b l r => cost l + change b (root l) + cost r + change b (root r)

end Extension

end OPR
