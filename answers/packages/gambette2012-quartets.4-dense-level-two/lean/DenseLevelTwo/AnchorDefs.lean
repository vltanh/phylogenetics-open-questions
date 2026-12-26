module

public import DenseLevelTwo.Defs

@[expose] public section

namespace DenseLevelTwo

abbrev Anchor := Fin 6
abbrev AnchorLayout := List Anchor × List Anchor × List Anchor
abbrev AnchorMatching := Anchor × Anchor × Anchor × Anchor

def anchorWords : List (List Anchor) :=
  (List.finRange 6).permutations'

def splitArms (word : List Anchor) (i j : ℕ) : AnchorLayout :=
  (word.take i, (word.drop i).take j, word.drop (i + j))

def layoutsFor (word : List Anchor) (i : ℕ) : List AnchorLayout :=
  (List.range (7 - i)).map (splitArms word i)

def allAnchorLayouts : List AnchorLayout :=
  anchorWords.flatMap (fun word => (List.range 7).flatMap (layoutsFor word))

def anchorFillers : List AnchorMatching :=
  [(0,1,2,3), (0,1,2,4), (0,1,2,5), (0,1,3,4), (0,1,3,5),
   (0,1,4,5), (0,2,3,4), (0,2,3,5), (0,2,4,5), (0,3,4,5),
   (1,2,3,4), (1,2,3,5), (1,2,4,5), (1,3,4,5), (2,3,4,5)]

def crosses (p q r s : Anchor) (a b : Anchor) : Bool :=
  (a == p && b == r) || (a == r && b == p) ||
  (a == q && b == s) || (a == s && b == q)

/-- The combinatorial display rule on a theta's arm orders. -/
def allowsAnchorMatching (arms : AnchorLayout) (q : AnchorMatching) : Bool :=
  let (a, b, c, d) := q
  let keep := fun x => x == a || x == b || x == c || x == d
  let x := arms.1.filter keep
  let y := arms.2.1.filter keep
  let z := arms.2.2.filter keep
  if !x.isEmpty && !y.isEmpty && !z.isEmpty then true
  else
    let cycle := if x.isEmpty then y ++ z.reverse
      else if y.isEmpty then x ++ z.reverse else x ++ y.reverse
    match cycle with
    | [p, q, r, s] => !crosses p q r s a b
    | _ => false

def acceptsThinAnchorTable (layout : AnchorLayout) : Bool :=
  (anchorFillers ++ extraAnchorQuartets).all (allowsAnchorMatching layout)

def allowedPairs : List (List Anchor) :=
  [[0, 3], [3, 0], [1, 4], [4, 1], [2, 5], [5, 2]]

def expectedAnchorLayouts : List AnchorLayout :=
  let a : List Anchor := [0, 3]
  let b : List Anchor := [1, 4]
  let c : List Anchor := [2, 5]
  let forward := [(a,b,c), (a,c,b), (b,a,c), (b,c,a), (c,a,b), (c,b,a)]
  forward ++ forward.map (fun (a,b,c) => (a.reverse,b.reverse,c.reverse))

def thinGood (layout : AnchorLayout) : Bool :=
  acceptsThinAnchorTable layout == expectedAnchorLayouts.contains layout

def thinWordGood (word : List Anchor) : Bool :=
  (List.range 7).all (fun i =>
    (List.range (7 - i)).all (fun j => thinGood (splitArms word i j)))

def thinAnchorFinset : Finset (Quartet Anchor) :=
  ((anchorFillers ++ extraAnchorQuartets).map (fun (a,b,c,d) => pairing a b c d)).toFinset

end DenseLevelTwo
