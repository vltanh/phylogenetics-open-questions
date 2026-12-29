import EvenFive.StatementProfile

namespace EvenFive
open RTree

open scoped Classical

/-- One Boolean for each leaf occurrence. -/
def Mask : RTree → Type
  | .leaf => Bool
  | .node l r => Mask l × Mask r

def masks : (t : RTree) → Finset (Mask t)
  | .leaf => (Finset.univ : Finset Bool)
  | .node l r => masks l ×ˢ masks r

def chosen : (t : RTree) → Mask t → ℕ
  | .leaf, x => Bool.toNat x
  | .node l r, x => chosen l (x : Mask l × Mask r).1 + chosen r (x : Mask l × Mask r).2

/-- Suppression skips an empty side. Each retained split must be balanced. -/
def inducesEven : (t : RTree) → Mask t → Prop
  | .leaf, _ => True
  | .node l r, x =>
      let a := (x : Mask l × Mask r).1
      let b := (x : Mask l × Mask r).2
      inducesEven l a ∧ inducesEven r b ∧
        (chosen l a = 0 ∨ chosen r b = 0 ∨
          (chosen l a ≤ chosen r b + 1 ∧ chosen r b ≤ chosen l a + 1))

noncomputable def selections (t : RTree) (k : ℕ) : Finset (Mask t) :=
  (masks t).filter (fun x => chosen t x=k ∧ inducesEven t x)

end EvenFive
