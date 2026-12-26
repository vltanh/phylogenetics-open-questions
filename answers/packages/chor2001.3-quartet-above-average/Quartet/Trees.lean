import Quartet.Transform

/-! Exact tree interpretation of the conditional probability table. Tree
nodes carry the union of descendant leaves as a four-bit mask. -/
namespace Quartet.Trees
inductive Tree where
  | leaf (taxon : Color)
  | fork (left right : Tree)
  deriving Repr

def join : Option Tree → Option Tree → Option Tree
  | none, t | t, none => t
  | some l, some r => some (.fork l r)

def comb (xs : List Color) : Option Tree :=
  xs.foldl (fun t x => join t (some (.leaf x))) none

def bin (x : Four) (perm : List Color) (c : Color) : Option Tree :=
  let atTaxon (i : Color) := if i=0 then x.1 else if i=1 then x.2.1 else if i=2 then x.2.2.1 else x.2.2.2
  comb (perm.filter (fun i => atTaxon i == c))

def tree (x : Four) (perm : List Color) (j : Split) : Option Tree :=
  let (p,q) := parts j (0,1,2,3)
  let b := bin x perm
  join (join (b p.1) (b p.2)) (join (b q.1) (b q.2))

/-- Descendant bitmask and the clades at all nodes. -/
def clades : Tree → Nat × List Nat
  | .leaf x => (1 <<< x.val, [1 <<< x.val])
  | .fork l r =>
    let (a,ls) := clades l
    let (b,rs) := clades r
    (a ||| b, (a ||| b) :: (ls ++ rs))

def displays (t : Option Tree) (i : Split) : Bool :=
  let (p,q) := parts i (0,1,2,3)
  let cover (v : Color × Color) : Nat := (1 <<< v.1.val) ||| (1 <<< v.2.val)
  match t with
  | none => false
  | some tr => let cls := (clades tr).2; cls.contains (cover p) || cls.contains (cover q)

def insertEvery (x : Color) : List Color → List (List Color)
  | [] => [[x]]
  | y::ys => (x::y::ys) :: (insertEvery x ys).map (y::·)

def orders : List Color → List (List Color)
  | [] => [[]]
  | x::xs => (orders xs).flatMap (insertEvery x)

theorem uniform_orders : (orders [0,1,2,3]).length = 24 ∧
    (orders [0,1,2,3]).Nodup ∧
    (∀ a b c d : Color, [a,b,c,d].Nodup → [a,b,c,d] ∈ orders [0,1,2,3]) := by decide +kernel

def votes (x : Four) (i : Split) : Nat :=
  (orders [0,1,2,3]).foldl (fun acc perm =>
    acc + ([0,1,2] : List Split).countP (fun sc => displays (tree x perm sc) i)) 0

set_option maxRecDepth 65536
set_option maxHeartbeats 50000000

/-- Check each prefix of the coloring separately to bound kernel memory. -/
private theorem row00 : ∀ (c d : Color) (i : Split),
    (votes (0,0,c,d) i : ℤ) = 24 * prob3 i (0,0,c,d) := by decide +kernel
private theorem row01 : ∀ (c d : Color) (i : Split),
    (votes (0,1,c,d) i : ℤ) = 24 * prob3 i (0,1,c,d) := by decide +kernel
private theorem row02 : ∀ (c d : Color) (i : Split),
    (votes (0,2,c,d) i : ℤ) = 24 * prob3 i (0,2,c,d) := by decide +kernel
private theorem row03 : ∀ (c d : Color) (i : Split),
    (votes (0,3,c,d) i : ℤ) = 24 * prob3 i (0,3,c,d) := by decide +kernel
private theorem row10 : ∀ (c d : Color) (i : Split),
    (votes (1,0,c,d) i : ℤ) = 24 * prob3 i (1,0,c,d) := by decide +kernel
private theorem row11 : ∀ (c d : Color) (i : Split),
    (votes (1,1,c,d) i : ℤ) = 24 * prob3 i (1,1,c,d) := by decide +kernel
private theorem row12 : ∀ (c d : Color) (i : Split),
    (votes (1,2,c,d) i : ℤ) = 24 * prob3 i (1,2,c,d) := by decide +kernel
private theorem row13 : ∀ (c d : Color) (i : Split),
    (votes (1,3,c,d) i : ℤ) = 24 * prob3 i (1,3,c,d) := by decide +kernel
private theorem row20 : ∀ (c d : Color) (i : Split),
    (votes (2,0,c,d) i : ℤ) = 24 * prob3 i (2,0,c,d) := by decide +kernel
private theorem row21 : ∀ (c d : Color) (i : Split),
    (votes (2,1,c,d) i : ℤ) = 24 * prob3 i (2,1,c,d) := by decide +kernel
private theorem row22 : ∀ (c d : Color) (i : Split),
    (votes (2,2,c,d) i : ℤ) = 24 * prob3 i (2,2,c,d) := by decide +kernel
private theorem row23 : ∀ (c d : Color) (i : Split),
    (votes (2,3,c,d) i : ℤ) = 24 * prob3 i (2,3,c,d) := by decide +kernel
private theorem row30 : ∀ (c d : Color) (i : Split),
    (votes (3,0,c,d) i : ℤ) = 24 * prob3 i (3,0,c,d) := by decide +kernel
private theorem row31 : ∀ (c d : Color) (i : Split),
    (votes (3,1,c,d) i : ℤ) = 24 * prob3 i (3,1,c,d) := by decide +kernel
private theorem row32 : ∀ (c d : Color) (i : Split),
    (votes (3,2,c,d) i : ℤ) = 24 * prob3 i (3,2,c,d) := by decide +kernel
private theorem row33 : ∀ (c d : Color) (i : Split),
    (votes (3,3,c,d) i : ℤ) = 24 * prob3 i (3,3,c,d) := by decide +kernel

theorem scaffold_table (a b c d : Color) (i : Split) :
    (votes (a,b,c,d) i : ℤ) = 24 * prob3 i (a,b,c,d) := by
  fin_cases a <;> fin_cases b
  · exact row00 c d i
  · exact row01 c d i
  · exact row02 c d i
  · exact row03 c d i
  · exact row10 c d i
  · exact row11 c d i
  · exact row12 c d i
  · exact row13 c d i
  · exact row20 c d i
  · exact row21 c d i
  · exact row22 c d i
  · exact row23 c d i
  · exact row30 c d i
  · exact row31 c d i
  · exact row32 c d i
  · exact row33 c d i

end Quartet.Trees
