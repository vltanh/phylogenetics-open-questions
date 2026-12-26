module
public import DiscoCount.Defs

@[expose] public noncomputable section

namespace DiscoCount

/-- Bits 0 through 3 stand for A, B, C, D. Bits 4 through 6 stand for
the second A, B, C when the stem of ABC produces a second copy.
The triples are the components incident at each unrooted branch vertex. -/
def rareWings (two : Bool) : List (ℕ × ℕ × ℕ) :=
  if two then
    [(1, 2, 124), (3, 4, 120), (7, 112, 8), (16, 32, 79), (48, 64, 15)]
  else
    [(1, 2, 12), (3, 4, 8)]

/-- The path from singleton bit x to singleton bit y in the restriction to m
uses exactly the separating vertices with a survivor in every wing. -/
def rareEdges (two : Bool) (m x y : ℕ) : ℕ :=
  1 + ((rareWings two).filter fun (a, b, c) =>
    (a &&& m) != 0 && (b &&& m) != 0 && (c &&& m) != 0 &&
    (a &&& (x ||| y)) != (x ||| y) && (b &&& (x ||| y)) != (x ||| y) &&
    (c &&& (x ||| y)) != (x ||| y)).length

def rareCopies (m i : ℕ) : List ℕ :=
  let x := 2 ^ i
  (if i < 3 then [x, 16*x] else [x]).filter fun z => (z &&& m) != 0

def rarePaths (clamp : Bool) (two : Bool) (m i j : ℕ) : List ℕ :=
  (rareCopies m i).flatMap fun x =>
    (rareCopies m j).map fun y =>
      let d := rareEdges two m x y
      if clamp then max 2 d else d

/-- After dividing by the survival factor for each queried rare taxon,
the constant term keeps exactly one copy of each such taxon and no other rare copies. -/
def rareMask (clamp : Bool) (m i j : ℕ) : Bool :=
  let bit := if clamp then 4 else 1
  let both := 17*bit
  (if i == (if clamp then 2 else 0) || j == (if clamp then 2 else 0)
    then (m &&& both) == bit || (m &&& both) == 16*bit else (m &&& both) == 0) &&
  (if i == 3 || j == 3 then (m &&& 8) == 8 else (m &&& 8) == 0)

/-- The common denominator is 32 per ABC founder. If clamp is true the rare
taxa are C,D and the two-leaf path has length two. Otherwise A,D are rare. -/
def rareWeight (clamp : Bool) (two : Bool) (m : ℕ) : ℕ :=
  let w := fun (a b c : ℕ) =>
    if clamp then (if (m &&& a) == 0 then 15 else 1)
    else (if (m &&& b) == 0 then 7 else 1) * (if (m &&& c) == 0 then 3 else 1)
  w 1 2 4 * (if two then w 16 32 64 else 1)

/-- Leading pair coverage after dividing out rare survival factors. -/
def rareDen (clamp : Bool) (two : Bool) (i j : ℕ) : ℚ :=
  let masks := (List.range (if two then 128 else 16)).filter fun m =>
    rareMask clamp m i j && !(rarePaths clamp two m i j).isEmpty
  ((masks.map (rareWeight clamp two)).sum : ℚ) / (if two then 1024 else 32)

/-- Leading weighted distance. The flag selects the uniform mean over
copy pairs within a family or their minimum. -/
def rareNum (clamp : Bool) (two mean : Bool) (i j : ℕ) : ℚ :=
  let masks := (List.range (if two then 128 else 16)).filter fun m => rareMask clamp m i j
  (masks.map fun m =>
    match rarePaths clamp two m i j with
    | [] => (0 : ℚ)
    | d :: ds =>
      (rareWeight clamp two m : ℚ) *
        (if mean then ((d :: ds).sum : ℚ) / (d :: ds).length
         else ((ds.foldl min d : ℕ) : ℚ))).sum / (if two then 1024 else 32)

def rareBase (clamp : Bool) (mean : Bool) (i j : ℕ) : ℚ :=
  rareNum clamp false mean i j / rareDen clamp false i j

def rareSlope (clamp : Bool) (mean : Bool) (i j : ℕ) : ℚ :=
  (rareNum clamp true mean i j - rareDen clamp true i j * rareBase clamp mean i j) / rareDen clamp false i j

def rareG (D : ℕ → ℕ → ℚ) : ℚ :=
  D 0 2 + D 1 3 - D 0 1 - D 2 3

def rareH (D : ℕ → ℕ → ℚ) : ℚ :=
  D 0 3 + D 1 2 - D 0 1 - D 2 3

end DiscoCount
