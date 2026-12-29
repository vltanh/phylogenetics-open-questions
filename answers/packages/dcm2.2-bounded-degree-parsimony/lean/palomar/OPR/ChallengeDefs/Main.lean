import OPR.ChallengeDefs.Semantic
import OPR.ChallengeDefs.Structural
import OPR.ChallengeDefs.Bounds
import OPR.ChallengeDefs.Budget

namespace OPR

def treeScore (cs : List (Clause α)) (t : BTree (Taxon α)) : Nat :=
  (cs.map (fun c => (fitch (t.map (character c))).1)).sum

inductive ProfileExtension : List (Clause α) → BTree (Taxon α) → Type where
  | nil {t} : ProfileExtension [] t
  | cons {c cs t} : Extension (t.map (character c)) → ProfileExtension cs t →
      ProfileExtension (c :: cs) t

namespace ProfileExtension

def cost : {cs : List (Clause α)} → {t : BTree (Taxon α)} → ProfileExtension cs t → Nat
  | _, _, .nil => 0
  | _, _, .cons e es => e.cost + cost es

end ProfileExtension

def OPRFeasible (vars : List α) (cs : List (Clause α)) (budget : Nat) : Prop :=
  ∃ t : BTree (Taxon α), Skeleton.Refines (skeleton vars) t ∧
    ∃ es : ProfileExtension cs t, es.cost ≤ budget

end OPR
