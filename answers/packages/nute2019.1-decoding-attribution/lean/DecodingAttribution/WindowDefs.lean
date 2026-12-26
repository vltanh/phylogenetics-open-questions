module
public import DecodingAttribution.Defs

@[expose] public noncomputable section

namespace DecodingAttribution

def windowLengths (n : ℕ) : Counts n := fun i => if i.val < 2 then 2 else 1

def windowAnchor (n : ℕ) : Column n :=
  (Finset.univ.filter fun i : Fin n => i.val < 2).image (fun i => (i,0))

def windowResidue {n : ℕ} (i : Fin n) : Residue n :=
  (i, if i.val < 2 then 1 else 0)

def windowBlock (n a b : ℕ) : Column n :=
  (Finset.univ.filter fun i : Fin n => a ≤ i.val ∧ i.val < b).image windowResidue

def windowDraw (n j : ℕ) : Alignment n :=
  windowAnchor n :: [windowBlock n 0 j, windowBlock n j (j+1),
    windowBlock n (j+1) (j+2), windowBlock n (j+2) n].filter (fun C => decide C.Nonempty)

def windowDraws (n : ℕ) : List (Alignment n) :=
  (List.range (n-1)).map (windowDraw n)

def windowDecode (n : ℕ) : Alignment n :=
  windowAnchor n :: (List.finRange n).map (fun i => {windowResidue i})

end DecodingAttribution
