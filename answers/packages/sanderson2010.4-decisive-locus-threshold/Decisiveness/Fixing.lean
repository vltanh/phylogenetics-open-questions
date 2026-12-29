import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Basic

/-! A labelled binary five-leaf tree is a quartet with the fifth taxon
attached on one of its five edges. We compute its two internal splits and
read rooted triples directly from those splits. -/
namespace Decisiveness.Fixing

abbrev Tree := Fin 3 × Fin 5

/-- The base quartet groups 0 with partner 1, 2, or 3. -/
def leftSide (q : Fin 3) (x : Fin 5) : Bool :=
  x.val == 0 || x.val == q.val + 1

/-- Internal splits are recorded by their two-leaf side. Edge 4 is central;
edges 0 through 3 are the corresponding pendant edges. Taxon 4 is the anchor. -/
def cherries (t : Tree) : (Fin 5 → Bool) × (Fin 5 → Bool) :=
  let left := leftSide t.1
  let right := fun x => x.val != 4 && !left x
  if t.2.val == 4 then (left, right)
  else (fun x => x == t.2 || x.val == 4, if left t.2 then right else left)

def separates (side : Fin 5 → Bool) (a b c d : Fin 5) : Bool :=
  (side a == side b) && (side c == side d) && (side a != side c)

def displays (t : Tree) (a b c d : Fin 5) : Bool :=
  let cuts := cherries t
  separates cuts.1 a b c d || separates cuts.2 a b c d

/-- Two tests specify a resolved rooted triple. The third resolution occurs
when both tests are false. -/
def rootedTriple (t : Tree) (a b c : Fin 5) : Bool × Bool :=
  (displays t a b c 4, displays t a c b 4)

def profile (t : Tree) :=
  (rootedTriple t 0 1 2, rootedTriple t 0 1 3,
   rootedTriple t 0 2 3, rootedTriple t 1 2 3)

theorem profile_injective : ∀ s t : Tree, profile s = profile t → s = t := by
  decide +kernel

end Decisiveness.Fixing
