import Mathlib

-- Independent literal definitions; no proof-library import.
namespace LeafVariance

def coeffKernel (r : ℤ) (n : ℕ) : ℚ :=
  ∏ k ∈ Finset.range n, (4 * (k : ℚ) + 2 * (r : ℚ)) / ((k : ℚ) + 1)

def catalanWeight (n : ℕ) : ℚ := -coeffKernel (-1) n / 2

def series01 (n : ℕ) : ℚ :=
  (3 / 4 : ℚ) * coeffKernel (0) n +
  (1 / 2 : ℚ) * coeffKernel (3) n +
  (-3 / 4 : ℚ) * coeffKernel (2) n +
  (-1 / 4 : ℚ) * coeffKernel (-1) n +
  (-1 / 4 : ℚ) * coeffKernel (1) n

def series02 (n : ℕ) : ℚ :=
  (9 / 8 : ℚ) * coeffKernel (0) n +
  (-19 : ℚ) * coeffKernel (6) n +
  (-65 / 8 : ℚ) * coeffKernel (3) n +
  (-7 / 8 : ℚ) * coeffKernel (5) n +
  (-5 / 2 : ℚ) * coeffKernel (2) n +
  (-3 / 8 : ℚ) * coeffKernel (1) n +
  (-1 / 8 : ℚ) * coeffKernel (-1) n +
  (19 / 2 : ℚ) * coeffKernel (7) n +
  (163 / 8 : ℚ) * coeffKernel (4) n

def series10 (n : ℕ) : ℚ :=
  (-1 / 4 : ℚ) * coeffKernel (0) n +
  (-1 / 4 : ℚ) * coeffKernel (1) n +
  (1 / 4 : ℚ) * coeffKernel (-1) n +
  (1 / 4 : ℚ) * coeffKernel (2) n

def series11 (n : ℕ) : ℚ :=
  (-3 / 8 : ℚ) * coeffKernel (0) n +
  (-27 / 8 : ℚ) * coeffKernel (5) n +
  (-13 / 8 : ℚ) * coeffKernel (4) n +
  (-3 / 8 : ℚ) * coeffKernel (1) n +
  (-1 / 4 : ℚ) * coeffKernel (2) n +
  (1 / 8 : ℚ) * coeffKernel (-1) n +
  (9 / 4 : ℚ) * coeffKernel (6) n +
  (29 / 8 : ℚ) * coeffKernel (3) n

def series20 (n : ℕ) : ℚ :=
  (1 / 8 : ℚ) * coeffKernel (0) n +
  (1 / 2 : ℚ) * coeffKernel (2) n +
  (-5 / 8 : ℚ) * coeffKernel (4) n +
  (-5 / 8 : ℚ) * coeffKernel (3) n +
  (-1 / 8 : ℚ) * coeffKernel (-1) n +
  (1 / 8 : ℚ) * coeffKernel (1) n +
  (5 / 8 : ℚ) * coeffKernel (5) n

def series21 (n : ℕ) : ℚ :=
  (3 / 16 : ℚ) * coeffKernel (0) n +
  (-48 : ℚ) * coeffKernel (8) n +
  (-495 / 16 : ℚ) * coeffKernel (4) n +
  (-209 / 8 : ℚ) * coeffKernel (7) n +
  (-189 / 16 : ℚ) * coeffKernel (5) n +
  (-1 / 16 : ℚ) * coeffKernel (-1) n +
  (3 / 16 : ℚ) * coeffKernel (1) n +
  (9 / 16 : ℚ) * coeffKernel (2) n +
  (163 / 16 : ℚ) * coeffKernel (3) n +
  (221 / 8 : ℚ) * coeffKernel (9) n +
  (1251 / 16 : ℚ) * coeffKernel (6) n

def series30 (n : ℕ) : ℚ :=
  (-1 / 16 : ℚ) * coeffKernel (0) n +
  (-123 / 16 : ℚ) * coeffKernel (6) n +
  (-63 / 16 : ℚ) * coeffKernel (3) n +
  (-57 / 8 : ℚ) * coeffKernel (7) n +
  (-1 / 16 : ℚ) * coeffKernel (1) n +
  (1 / 16 : ℚ) * coeffKernel (-1) n +
  (7 / 16 : ℚ) * coeffKernel (2) n +
  (27 / 16 : ℚ) * coeffKernel (4) n +
  (45 / 8 : ℚ) * coeffKernel (8) n +
  (177 / 16 : ℚ) * coeffKernel (5) n

def series40 (n : ℕ) : ℚ :=
  (1 / 32 : ℚ) * coeffKernel (0) n +
  (1 / 2 : ℚ) * coeffKernel (2) n +
  (-5391 / 32 : ℚ) * coeffKernel (9) n +
  (-651 / 4 : ℚ) * coeffKernel (10) n +
  (-459 / 2 : ℚ) * coeffKernel (6) n +
  (-407 / 32 : ℚ) * coeffKernel (3) n +
  (-1 / 32 : ℚ) * coeffKernel (-1) n +
  (1 / 32 : ℚ) * coeffKernel (1) n +
  (671 / 16 : ℚ) * coeffKernel (4) n +
  (727 / 16 : ℚ) * coeffKernel (5) n +
  (1029 / 32 : ℚ) * coeffKernel (7) n +
  (3315 / 32 : ℚ) * coeffKernel (11) n +
  (11193 / 32 : ℚ) * coeffKernel (8) n

def pdaMeanNumerator (n : ℕ) : ℚ :=
  (n : ℚ) * series01 n - series20 n

def pdaSecondNumerator (n : ℕ) : ℚ :=
  (n : ℚ) ^ 2 * series02 n - 2 * (n : ℚ) * series21 n + series40 n

def pdaMean (n : ℕ) : ℚ :=
  pdaMeanNumerator n / (catalanWeight n * (n : ℚ) ^ 2)

def pdaSecond (n : ℕ) : ℚ :=
  pdaSecondNumerator n / (catalanWeight n * (n : ℚ) ^ 4)

def pdaVariance (n : ℕ) : ℚ := pdaSecond n - pdaMean n ^ 2

def harmonic (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range n, 1 / ((k : ℚ) + 1)

def harmonic2 (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range n, 1 / (((k : ℚ) + 1) ^ 2)

def yuleMean (n : ℕ) : ℚ :=
  2 * ((n : ℚ) + 1) * harmonic n / (n : ℚ) - 5 + 1 / (n : ℚ)

def yuleVariance (n : ℕ) : ℚ :=
  (124 * (n : ℚ) ^ 3 + 1095 * (n : ℚ) ^ 2 + 2336 * (n : ℚ) - 27) /
      (9 * (n : ℚ) ^ 3) -
  8 * ((n : ℚ) + 1) * (harmonic n) ^ 2 / (n : ℚ) ^ 2 -
  2 * (13 * (n : ℚ) ^ 2 + 98 * (n : ℚ) + 77) * harmonic n / (n : ℚ) ^ 3 -
  4 * ((n : ℚ) ^ 2 - 1) * harmonic2 n / (n : ℚ) ^ 2

inductive Tree where
  | leaf : Tree
  | fork : Tree → Tree → Tree
  deriving DecidableEq, Repr

def Tree.depths : Tree → List ℚ
  | .leaf => [0]
  | .fork l r => (l.depths ++ r.depths).map (fun d => d + 1)

def Tree.leaves : Tree → ℕ
  | .leaf => 1
  | .fork l r => l.leaves + r.leaves

def splitDepths : List ℚ → List (List ℚ)
  | [] => []
  | d :: ds => ((d + 1) :: (d + 1) :: ds) ::
      (splitDepths ds).map (List.cons d)

def Tree.grow : Tree → List Tree
  | .leaf => [.fork .leaf .leaf]
  | .fork l r => (l.grow.map (fun u => .fork u r)) ++
      (r.grow.map (fun u => .fork l u))

def depthHistories : ℕ → List (List ℚ)
  | 0 => [[0]]
  | k + 1 => (depthHistories k).flatMap splitDepths

def treeHistories : ℕ → List Tree
  | 0 => [.leaf]
  | k + 1 => (treeHistories k).flatMap Tree.grow

def yuleExpectation (k : ℕ) (f : List ℚ → ℚ) : ℚ :=
  ((depthHistories k).map f).sum / (k.factorial : ℚ)

def leafVariance (xs : List ℚ) : ℚ :=
  (xs.map (fun d => d ^ 2)).sum / (xs.length : ℚ) -
    (xs.sum / (xs.length : ℚ)) ^ 2

def yuleActualMean (k : ℕ) : ℚ := yuleExpectation k leafVariance

def yuleActualVariance (k : ℕ) : ℚ :=
  yuleExpectation k (fun xs => leafVariance xs ^ 2) - yuleActualMean k ^ 2

abbrev Stats := Fin 5 → ℚ

def statistics (xs : List ℚ) : Stats :=
  fun i => (xs.map (fun d => d ^ i.val)).sum

def updateStats (x : Stats) (d : ℚ) : Stats := ![
  x 0 + 1,
  x 1 + d + 2,
  x 2 + d ^ 2 + 4 * d + 2,
  x 3 + d ^ 3 + 6 * d ^ 2 + 6 * d + 2,
  x 4 + d ^ 4 + 8 * d ^ 3 + 12 * d ^ 2 + 8 * d + 2]

def varianceNumerator (x : Stats) : ℚ := x 0 * x 2 - (x 1)^2

def cert11 (x : Stats) : ℚ :=
  ((-140 / 3 : ℚ) * (x 0))

def cert21 (x : Stats) : ℚ :=
  (((-114) * ((x 0) ^ 2)) + (3 * ((x 2) ^ 2)) + (8 * ((x 1) ^ 2)) + (10 * (x 0)) + ((x 0) * (x 4)) + ((-8) * (x 0) * (x 2)) + ((-4) * (x 3) * (x 1)))

def cert22 (x : Stats) : ℚ :=
  (((-110) * (x 0)) + ((-24) * ((x 1) ^ 2)) + ((-14) * ((x 0) ^ 2)) + (24 * (x 0) * (x 2)))

def cert23 (x : Stats) : ℚ :=
  ((48 * (x 0)) + (48 * ((x 0) ^ 2)))

def cert31 (x : Stats) : ℚ :=
  (((-70) * ((x 0) ^ 3)) + ((-38) * (x 0)) + ((-24) * ((x 1) ^ 2)) + ((-16) * ((x 1) ^ 3)) + ((-6) * ((x 2) ^ 2)) + (48 * ((x 0) ^ 2)) + ((-1) * (x 4) * ((x 0) ^ 2)) + ((-24) * (x 2) * ((x 0) ^ 2)) + ((-8) * (x 3) * ((x 0) ^ 2)) + ((-3) * (x 0) * ((x 2) ^ 2)) + ((-2) * (x 0) * (x 4)) + (8 * (x 3) * (x 1)) + (24 * (x 0) * (x 2)) + (24 * (x 0) * ((x 1) ^ 2)) + (4 * (x 0) * (x 3) * (x 1)) + (24 * (x 0) * (x 2) * (x 1)))

def cert32 (x : Stats) : ℚ :=
  (((-150) * ((x 0) ^ 2)) + ((-66) * ((x 0) ^ 3)) + (12 * (x 0)) + (48 * ((x 1) ^ 2)) + ((-48) * (x 0) * (x 2)) + ((-24) * (x 2) * ((x 0) ^ 2)) + (24 * (x 0) * ((x 1) ^ 2)))

def cert33 (x : Stats) : ℚ :=
  (((-144) * ((x 0) ^ 2)) + ((-96) * (x 0)) + ((-48) * ((x 0) ^ 3)))

def cert41 (x : Stats) : ℚ :=
  (((x 1) ^ 4) + (3 * ((x 2) ^ 2)) + (16 * ((x 1) ^ 2)) + (16 * ((x 1) ^ 3)) + (66 * ((x 0) ^ 2)) + (70 * ((x 0) ^ 3)) + ((224 / 3 : ℚ) * (x 0)) + ((x 0) * (x 4)) + ((x 4) * ((x 0) ^ 2)) + (((x 0) ^ 2) * ((x 2) ^ 2)) + ((-24) * (x 0) * ((x 1) ^ 2)) + ((-16) * (x 0) * (x 2)) + ((-4) * (x 3) * (x 1)) + (3 * (x 0) * ((x 2) ^ 2)) + (8 * (x 3) * ((x 0) ^ 2)) + (24 * (x 2) * ((x 0) ^ 2)) + ((-24) * (x 0) * (x 2) * (x 1)) + ((-4) * (x 0) * (x 3) * (x 1)) + ((-2) * (x 0) * (x 2) * ((x 1) ^ 2)))

def cert42 (x : Stats) : ℚ :=
  (((-56) * (x 0)) + ((-24) * ((x 0) ^ 2)) + ((-24) * ((x 1) ^ 2)) + ((-20) * (x 0) * ((x 1) ^ 2)) + ((-4) * ((x 0) ^ 2) * ((x 1) ^ 2)) + (4 * (x 2) * ((x 0) ^ 3)) + (20 * (x 2) * ((x 0) ^ 2)) + (24 * (x 0) * (x 2)))

def cert43 (x : Stats) : ℚ :=
  ((8 * ((x 0) ^ 4)) + (48 * (x 0)) + (48 * ((x 0) ^ 3)) + (88 * ((x 0) ^ 2)))

def cert51 (x : Stats) : ℚ :=
  (4 * (x 0))

def cert52 (x : Stats) : ℚ :=
  (((-1) * ((x 1) ^ 2)) + ((-4) * (x 0)) + ((x 0) * (x 2)))

def cert53 (x : Stats) : ℚ :=
  ((2 * (x 0)) + (2 * ((x 0) ^ 2)))

def delta11 (x : Stats) : Fin 5 → ℚ :=
  ![(-140 / 3 : ℚ),
    0,
    0,
    0,
    0]

def delta21 (x : Stats) : Fin 5 → ℚ :=
  ![((-90) + (x 4) + ((-242) * (x 0)) + ((-8) * (x 3)) + (4 * (x 2)) + (24 * (x 1))),
    (((-24) * (x 0)) + ((-8) * (x 1)) + ((-4) * (x 3)) + (24 * (x 2))),
    (((-24) * (x 1)) + (4 * (x 0)) + (6 * (x 2))),
    (((-4) * (x 1)) + (8 * (x 0))),
    (x 0)]

def delta22 (x : Stats) : Fin 5 → ℚ :=
  ![((-172) + ((-96) * (x 1)) + (20 * (x 0)) + (24 * (x 2))),
    (((-48) * (x 1)) + (96 * (x 0))),
    (24 * (x 0)),
    0,
    0]

def delta23 (x : Stats) : Fin 5 → ℚ :=
  ![(96 + (96 * (x 0))),
    0,
    0,
    0,
    0]

def delta31 (x : Stats) : Fin 5 → ℚ :=
  ![((-102) + ((-276) * ((x 0) ^ 2)) + ((-120) * (x 1)) + ((-72) * ((x 1) ^ 2)) + ((-6) * (x 0)) + ((-3) * (x 4)) + ((-3) * ((x 2) ^ 2)) + (12 * (x 2)) + (16 * (x 3)) + ((-12) * (x 0) * (x 2)) + ((-8) * (x 0) * (x 3)) + ((-2) * (x 0) * (x 4)) + (4 * (x 3) * (x 1)) + (24 * (x 2) * (x 1)) + (152 * (x 0) * (x 1))),
    (((-152) * ((x 0) ^ 2)) + ((-48) * (x 2)) + ((-48) * ((x 1) ^ 2)) + ((-24) * (x 1)) + (12 * (x 3)) + (120 * (x 0)) + (4 * (x 0) * (x 3)) + (168 * (x 0) * (x 1))),
    (((-84) * ((x 0) ^ 2)) + ((-18) * (x 2)) + (12 * (x 0)) + (48 * (x 1)) + ((-6) * (x 0) * (x 2)) + (48 * (x 0) * (x 1))),
    (((-16) * (x 0)) + ((-16) * ((x 0) ^ 2)) + (12 * (x 1)) + (4 * (x 0) * (x 1))),
    (((-1) * ((x 0) ^ 2)) + ((-3) * (x 0)))]

def delta32 (x : Stats) : Fin 5 → ℚ :=
  ![((-60) + ((-594) * (x 0)) + ((-246) * ((x 0) ^ 2)) + ((-72) * (x 2)) + (24 * ((x 1) ^ 2)) + (288 * (x 1)) + ((-48) * (x 0) * (x 2)) + (96 * (x 0) * (x 1))),
    (((-288) * (x 0)) + ((-96) * ((x 0) ^ 2)) + (144 * (x 1)) + (48 * (x 0) * (x 1))),
    (((-72) * (x 0)) + ((-24) * ((x 0) ^ 2))),
    0,
    0]

def delta33 (x : Stats) : Fin 5 → ℚ :=
  ![((-288) + ((-432) * (x 0)) + ((-144) * ((x 0) ^ 2))),
    0,
    0,
    0,
    0]

def delta41 (x : Stats) : Fin 5 → ℚ :=
  ![((728 / 3 : ℚ) + ((-20) * (x 2)) + ((-8) * (x 3)) + (2 * (x 4)) + (4 * ((x 2) ^ 2)) + (8 * ((x 1) ^ 3)) + (92 * ((x 1) ^ 2)) + (112 * (x 1)) + (240 * (x 0)) + (280 * ((x 0) ^ 2)) + ((-168) * (x 0) * (x 1)) + ((-32) * (x 2) * (x 1)) + ((-4) * (x 0) * ((x 1) ^ 2)) + ((-4) * (x 3) * (x 1)) + ((-2) * (x 2) * ((x 1) ^ 2)) + (2 * (x 0) * (x 4)) + (2 * (x 0) * ((x 2) ^ 2)) + (4 * (x 2) * ((x 0) ^ 2)) + (8 * (x 0) * (x 3)) + (12 * (x 0) * (x 2)) + ((-8) * (x 0) * (x 2) * (x 1))),
    (((-112) * (x 0)) + ((-8) * (x 3)) + (4 * ((x 1) ^ 3)) + (24 * (x 2)) + (40 * (x 1)) + (64 * ((x 1) ^ 2)) + (168 * ((x 0) ^ 2)) + ((-208) * (x 0) * (x 1)) + ((-8) * (x 0) * ((x 1) ^ 2)) + ((-4) * (x 0) * (x 3)) + ((-4) * (x 2) * (x 1)) + (8 * (x 0) * (x 2)) + (8 * (x 2) * ((x 0) ^ 2)) + ((-4) * (x 0) * (x 2) * (x 1))),
    (((-24) * (x 1)) + ((-20) * (x 0)) + (4 * ((x 1) ^ 2)) + (12 * (x 2)) + (104 * ((x 0) ^ 2)) + ((-72) * (x 0) * (x 1)) + ((-2) * (x 0) * ((x 1) ^ 2)) + (2 * (x 2) * ((x 0) ^ 2)) + (8 * (x 0) * (x 2))),
    (((-8) * (x 1)) + (8 * (x 0)) + (24 * ((x 0) ^ 2)) + ((-8) * (x 0) * (x 1))),
    ((2 * (x 0)) + (2 * ((x 0) ^ 2)))]

def delta42 (x : Stats) : Fin 5 → ℚ :=
  ![((-176) + ((-192) * (x 1)) + ((-24) * ((x 1) ^ 2)) + ((-8) * (x 0)) + (8 * ((x 0) ^ 3)) + (48 * (x 2)) + (48 * ((x 0) ^ 2)) + ((-112) * (x 0) * (x 1)) + ((-16) * (x 1) * ((x 0) ^ 2)) + ((-8) * (x 0) * ((x 1) ^ 2)) + (12 * (x 2) * ((x 0) ^ 2)) + (52 * (x 0) * (x 2))),
    (((-96) * (x 1)) + (16 * ((x 0) ^ 3)) + (112 * ((x 0) ^ 2)) + (192 * (x 0)) + ((-56) * (x 0) * (x 1)) + ((-8) * (x 1) * ((x 0) ^ 2))),
    ((4 * ((x 0) ^ 3)) + (28 * ((x 0) ^ 2)) + (48 * (x 0))),
    0,
    0]

def delta43 (x : Stats) : Fin 5 → ℚ :=
  ![(192 + (32 * ((x 0) ^ 3)) + (192 * ((x 0) ^ 2)) + (352 * (x 0))),
    0,
    0,
    0,
    0]

def delta51 (x : Stats) : Fin 5 → ℚ :=
  ![4,
    0,
    0,
    0,
    0]

def delta52 (x : Stats) : Fin 5 → ℚ :=
  ![((-6) + (x 2) + ((-4) * (x 1)) + (2 * (x 0))),
    (((-2) * (x 1)) + (4 * (x 0))),
    (x 0),
    0,
    0]

def delta53 (x : Stats) : Fin 5 → ℚ :=
  ![(4 + (4 * (x 0))),
    0,
    0,
    0,
    0]

def jet0 (r k : ℕ) : ℚ :=
  ∏ j ∈ Finset.range k, ((j : ℚ) + 1 + r) / ((j : ℚ) + 1)

def jetH (r k : ℕ) : ℚ :=
  ∑ j ∈ Finset.range k, 1 / ((j : ℚ) + 1 + r)

def jetH2 (r k : ℕ) : ℚ :=
  ∑ j ∈ Finset.range k, 1 / (((j : ℚ) + 1 + r) ^ 2)

def jet1 (r k : ℕ) : ℚ := jet0 r k * jetH r k

def jet2 (r k : ℕ) : ℚ := jet0 r k * (jetH r k ^ 2 - jetH2 r k) / 2

def yuleMoment (k : ℕ) (f : Stats → ℚ) : ℚ :=
  yuleExpectation k (fun xs => f (statistics xs))

def yuleW2Jets (k : ℕ) : ℚ :=
  (-140 / 3) * jet0 1 k +
  (-104) * jet0 2 k + (-124) * jet1 2 k + 96 * jet2 2 k +
  (-60) * jet0 3 k + (-204) * jet1 3 k + (-288) * jet2 3 k +
  (632 / 3) * jet0 4 k + (-80) * jet1 4 k + 192 * jet2 4 k

def risingFactor (r k : ℕ) : ℚ :=
  let n := (k : ℚ) + 1
  match r with
  | 1 => n
  | 2 => n * (n + 1) / 2
  | 3 => n * (n + 1) * (n + 2) / 6
  | 4 => n * (n + 1) * (n + 2) * (n + 3) / 24
  | _ => 0

def pdaCentralRatio (n : ℕ) : ℚ :=
  ∏ k ∈ Finset.range (n-1), 2 * ((k : ℚ)+1) / (2*(k : ℚ)+1)

def pdaFactor (r : ℕ) (x R : ℚ) : ℚ :=
  match r with
  | 1 => 4*x-2
  | 2 => 4*x*R
  | 3 => (4*x-2)*(2*x+1)
  | 4 => 4*x*R*(x+1)
  | 5 => (4*x-2)*(2*x+1)*(2*x+3)/3
  | 6 => 4*x*R*(x+1)*(x+2)/2
  | 7 => (4*x-2)*(2*x+1)*(2*x+3)*(2*x+5)/15
  | 8 => 4*x*R*(x+1)*(x+2)*(x+3)/6
  | 9 => (4*x-2)*(2*x+1)*(2*x+3)*(2*x+5)*(2*x+7)/105
  | 10 => 4*x*R*(x+1)*(x+2)*(x+3)*(x+4)/24
  | 11 => (4*x-2)*(2*x+1)*(2*x+3)*(2*x+5)*(2*x+7)*(2*x+9)/945
  | _ => 0

def pdaMeanClosed (n : ℕ) : ℚ :=
  ((n : ℚ)-1) * (-3*pdaCentralRatio n+4*(n : ℚ)-2) / (6*(n : ℚ))

def pdaVarianceClosed (n : ℕ) : ℚ :=
  -((n : ℚ)-1)^2 * (pdaCentralRatio n)^2 / (4*(n : ℚ)^2) +
  pdaCentralRatio n *
    (-11*(n : ℚ)/24 - 47/48 + 5/(6*(n : ℚ)) +
      35/(48*(n : ℚ)^2) - 1/(8*(n : ℚ)^3)) +
  8*(n : ℚ)^2/45 + 244*(n : ℚ)/105 - 754/315 -
    1/(15*(n : ℚ)) - 26/(63*(n : ℚ)^2) + 13/(35*(n : ℚ)^3)

abbrev Sequence := ℕ → ℚ

def convolution (f g : Sequence) (n : ℕ) : ℚ :=
  ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, f ij.1 * g ij.2

def euler (f : Sequence) (n : ℕ) : ℚ := (n : ℚ) * f n

def leafSequence (n : ℕ) : ℚ := if n = 1 then 1 else 0

def series00 (n : ℕ) : ℚ :=
  (1 / 2 : ℚ) * coeffKernel 0 n + (-1 / 2 : ℚ) * coeffKernel (-1) n

noncomputable def planeTrees : ℕ → List Tree
  | 0 => []
  | 1 => [.leaf]
  | n + 2 => (Finset.HasAntidiagonal.antidiagonal (n + 2)).attach.toList.flatMap fun p =>
      if hp : 0 < p.val.1 ∧ 0 < p.val.2 then
        (planeTrees p.val.1).flatMap fun l =>
          (planeTrees p.val.2).map (fun r => .fork l r)
      else []
termination_by n => n
decreasing_by
  all_goals
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp p.property
    omega

noncomputable def pdaSum (n : ℕ) (f : Tree → ℚ) : ℚ :=
  ((planeTrees n).map f).sum

noncomputable def splitSum (n : ℕ) (f : Tree → Tree → ℚ) : ℚ :=
  ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
    ((planeTrees ij.1).map fun l =>
      ((planeTrees ij.2).map fun r => f l r).sum).sum

def treeS (t : Tree) : ℚ := t.depths.sum

def treeQ (t : Tree) : ℚ := (t.depths.map (fun d => d ^ 2)).sum

def degrees (j : Fin 9) : ℕ × ℕ :=
  ![(0,0), (1,0), (0,1), (2,0), (1,1), (3,0), (0,2), (2,1), (4,0)] j

def treeMonomial (j : Fin 9) (t : Tree) : ℚ :=
  treeS t ^ (degrees j).1 * treeQ t ^ (degrees j).2

noncomputable def rawMoment (j : Fin 9) (n : ℕ) : ℚ := pdaSum n (treeMonomial j)

def rootPolynomial (j : Fin 9) (n : ℚ) (l r : Tree) : ℚ :=
  (treeS l + treeS r + n) ^ (degrees j).1 *
    (treeQ l + treeQ r + 2 * treeS l + 2 * treeS r + n) ^ (degrees j).2

noncomputable def pdaActualMean (n : ℕ) : ℚ :=
  pdaSum n (fun t => leafVariance t.depths) / (planeTrees n).length

noncomputable def pdaActualVariance (n : ℕ) : ℚ :=
  pdaSum n (fun t => leafVariance t.depths ^ 2) / (planeTrees n).length -
    pdaActualMean n ^ 2

def rootUpdate (A : Fin 9 → Sequence) (j : Fin 9) (n : ℕ) : ℚ :=
  match j.val with
  | 0 => 1 * (convolution (A 0) (A 0)) n
  | 1 => 1 * (convolution (A 1) (A 0)) n +
      1 * (convolution (A 0) (A 1)) n +
      1 * ((euler^[1]) (convolution (A 0) (A 0))) n
  | 2 => 2 * (convolution (A 1) (A 0)) n +
      1 * (convolution (A 2) (A 0)) n +
      2 * (convolution (A 0) (A 1)) n +
      1 * (convolution (A 0) (A 2)) n +
      1 * ((euler^[1]) (convolution (A 0) (A 0))) n
  | 3 => 1 * (convolution (A 3) (A 0)) n +
      2 * (convolution (A 1) (A 1)) n +
      2 * ((euler^[1]) (convolution (A 1) (A 0))) n +
      1 * (convolution (A 0) (A 3)) n +
      2 * ((euler^[1]) (convolution (A 0) (A 1))) n +
      1 * ((euler^[2]) (convolution (A 0) (A 0))) n
  | 4 => 2 * (convolution (A 3) (A 0)) n +
      1 * (convolution (A 4) (A 0)) n +
      4 * (convolution (A 1) (A 1)) n +
      1 * (convolution (A 1) (A 2)) n +
      3 * ((euler^[1]) (convolution (A 1) (A 0))) n +
      1 * (convolution (A 2) (A 1)) n +
      1 * ((euler^[1]) (convolution (A 2) (A 0))) n +
      2 * (convolution (A 0) (A 3)) n +
      1 * (convolution (A 0) (A 4)) n +
      3 * ((euler^[1]) (convolution (A 0) (A 1))) n +
      1 * ((euler^[1]) (convolution (A 0) (A 2))) n +
      1 * ((euler^[2]) (convolution (A 0) (A 0))) n
  | 5 => 1 * (convolution (A 5) (A 0)) n +
      3 * (convolution (A 3) (A 1)) n +
      3 * ((euler^[1]) (convolution (A 3) (A 0))) n +
      3 * (convolution (A 1) (A 3)) n +
      6 * ((euler^[1]) (convolution (A 1) (A 1))) n +
      3 * ((euler^[2]) (convolution (A 1) (A 0))) n +
      1 * (convolution (A 0) (A 5)) n +
      3 * ((euler^[1]) (convolution (A 0) (A 3))) n +
      3 * ((euler^[2]) (convolution (A 0) (A 1))) n +
      1 * ((euler^[3]) (convolution (A 0) (A 0))) n
  | 6 => 4 * (convolution (A 3) (A 0)) n +
      4 * (convolution (A 4) (A 0)) n +
      8 * (convolution (A 1) (A 1)) n +
      4 * (convolution (A 1) (A 2)) n +
      4 * ((euler^[1]) (convolution (A 1) (A 0))) n +
      1 * (convolution (A 6) (A 0)) n +
      4 * (convolution (A 2) (A 1)) n +
      2 * (convolution (A 2) (A 2)) n +
      2 * ((euler^[1]) (convolution (A 2) (A 0))) n +
      4 * (convolution (A 0) (A 3)) n +
      4 * (convolution (A 0) (A 4)) n +
      4 * ((euler^[1]) (convolution (A 0) (A 1))) n +
      1 * (convolution (A 0) (A 6)) n +
      2 * ((euler^[1]) (convolution (A 0) (A 2))) n +
      1 * ((euler^[2]) (convolution (A 0) (A 0))) n
  | 7 => 2 * (convolution (A 5) (A 0)) n +
      1 * (convolution (A 7) (A 0)) n +
      6 * (convolution (A 3) (A 1)) n +
      1 * (convolution (A 3) (A 2)) n +
      5 * ((euler^[1]) (convolution (A 3) (A 0))) n +
      2 * (convolution (A 4) (A 1)) n +
      2 * ((euler^[1]) (convolution (A 4) (A 0))) n +
      6 * (convolution (A 1) (A 3)) n +
      2 * (convolution (A 1) (A 4)) n +
      10 * ((euler^[1]) (convolution (A 1) (A 1))) n +
      2 * ((euler^[1]) (convolution (A 1) (A 2))) n +
      4 * ((euler^[2]) (convolution (A 1) (A 0))) n +
      1 * (convolution (A 2) (A 3)) n +
      2 * ((euler^[1]) (convolution (A 2) (A 1))) n +
      1 * ((euler^[2]) (convolution (A 2) (A 0))) n +
      2 * (convolution (A 0) (A 5)) n +
      1 * (convolution (A 0) (A 7)) n +
      5 * ((euler^[1]) (convolution (A 0) (A 3))) n +
      2 * ((euler^[1]) (convolution (A 0) (A 4))) n +
      4 * ((euler^[2]) (convolution (A 0) (A 1))) n +
      1 * ((euler^[2]) (convolution (A 0) (A 2))) n +
      1 * ((euler^[3]) (convolution (A 0) (A 0))) n
  | 8 => 1 * (convolution (A 8) (A 0)) n +
      4 * (convolution (A 5) (A 1)) n +
      4 * ((euler^[1]) (convolution (A 5) (A 0))) n +
      6 * (convolution (A 3) (A 3)) n +
      12 * ((euler^[1]) (convolution (A 3) (A 1))) n +
      6 * ((euler^[2]) (convolution (A 3) (A 0))) n +
      4 * (convolution (A 1) (A 5)) n +
      12 * ((euler^[1]) (convolution (A 1) (A 3))) n +
      12 * ((euler^[2]) (convolution (A 1) (A 1))) n +
      4 * ((euler^[3]) (convolution (A 1) (A 0))) n +
      1 * (convolution (A 0) (A 8)) n +
      4 * ((euler^[1]) (convolution (A 0) (A 5))) n +
      6 * ((euler^[2]) (convolution (A 0) (A 3))) n +
      4 * ((euler^[3]) (convolution (A 0) (A 1))) n +
      1 * ((euler^[4]) (convolution (A 0) (A 0))) n
  | _ => 0

def rootExpanded (j : Fin 9) (n : ℚ) (l r : Tree) : ℚ :=
  match j.val with
  | 0 => (1 * n ^ 0) * (treeMonomial 0 l * treeMonomial 0 r)
  | 1 => (1 * n ^ 0) * (treeMonomial 1 l * treeMonomial 0 r) +
      (1 * n ^ 0) * (treeMonomial 0 l * treeMonomial 1 r) +
      (1 * n ^ 1) * (treeMonomial 0 l * treeMonomial 0 r)
  | 2 => (2 * n ^ 0) * (treeMonomial 1 l * treeMonomial 0 r) +
      (1 * n ^ 0) * (treeMonomial 2 l * treeMonomial 0 r) +
      (2 * n ^ 0) * (treeMonomial 0 l * treeMonomial 1 r) +
      (1 * n ^ 0) * (treeMonomial 0 l * treeMonomial 2 r) +
      (1 * n ^ 1) * (treeMonomial 0 l * treeMonomial 0 r)
  | 3 => (1 * n ^ 0) * (treeMonomial 3 l * treeMonomial 0 r) +
      (2 * n ^ 0) * (treeMonomial 1 l * treeMonomial 1 r) +
      (2 * n ^ 1) * (treeMonomial 1 l * treeMonomial 0 r) +
      (1 * n ^ 0) * (treeMonomial 0 l * treeMonomial 3 r) +
      (2 * n ^ 1) * (treeMonomial 0 l * treeMonomial 1 r) +
      (1 * n ^ 2) * (treeMonomial 0 l * treeMonomial 0 r)
  | 4 => (2 * n ^ 0) * (treeMonomial 3 l * treeMonomial 0 r) +
      (1 * n ^ 0) * (treeMonomial 4 l * treeMonomial 0 r) +
      (4 * n ^ 0) * (treeMonomial 1 l * treeMonomial 1 r) +
      (1 * n ^ 0) * (treeMonomial 1 l * treeMonomial 2 r) +
      (3 * n ^ 1) * (treeMonomial 1 l * treeMonomial 0 r) +
      (1 * n ^ 0) * (treeMonomial 2 l * treeMonomial 1 r) +
      (1 * n ^ 1) * (treeMonomial 2 l * treeMonomial 0 r) +
      (2 * n ^ 0) * (treeMonomial 0 l * treeMonomial 3 r) +
      (1 * n ^ 0) * (treeMonomial 0 l * treeMonomial 4 r) +
      (3 * n ^ 1) * (treeMonomial 0 l * treeMonomial 1 r) +
      (1 * n ^ 1) * (treeMonomial 0 l * treeMonomial 2 r) +
      (1 * n ^ 2) * (treeMonomial 0 l * treeMonomial 0 r)
  | 5 => (1 * n ^ 0) * (treeMonomial 5 l * treeMonomial 0 r) +
      (3 * n ^ 0) * (treeMonomial 3 l * treeMonomial 1 r) +
      (3 * n ^ 1) * (treeMonomial 3 l * treeMonomial 0 r) +
      (3 * n ^ 0) * (treeMonomial 1 l * treeMonomial 3 r) +
      (6 * n ^ 1) * (treeMonomial 1 l * treeMonomial 1 r) +
      (3 * n ^ 2) * (treeMonomial 1 l * treeMonomial 0 r) +
      (1 * n ^ 0) * (treeMonomial 0 l * treeMonomial 5 r) +
      (3 * n ^ 1) * (treeMonomial 0 l * treeMonomial 3 r) +
      (3 * n ^ 2) * (treeMonomial 0 l * treeMonomial 1 r) +
      (1 * n ^ 3) * (treeMonomial 0 l * treeMonomial 0 r)
  | 6 => (4 * n ^ 0) * (treeMonomial 3 l * treeMonomial 0 r) +
      (4 * n ^ 0) * (treeMonomial 4 l * treeMonomial 0 r) +
      (8 * n ^ 0) * (treeMonomial 1 l * treeMonomial 1 r) +
      (4 * n ^ 0) * (treeMonomial 1 l * treeMonomial 2 r) +
      (4 * n ^ 1) * (treeMonomial 1 l * treeMonomial 0 r) +
      (1 * n ^ 0) * (treeMonomial 6 l * treeMonomial 0 r) +
      (4 * n ^ 0) * (treeMonomial 2 l * treeMonomial 1 r) +
      (2 * n ^ 0) * (treeMonomial 2 l * treeMonomial 2 r) +
      (2 * n ^ 1) * (treeMonomial 2 l * treeMonomial 0 r) +
      (4 * n ^ 0) * (treeMonomial 0 l * treeMonomial 3 r) +
      (4 * n ^ 0) * (treeMonomial 0 l * treeMonomial 4 r) +
      (4 * n ^ 1) * (treeMonomial 0 l * treeMonomial 1 r) +
      (1 * n ^ 0) * (treeMonomial 0 l * treeMonomial 6 r) +
      (2 * n ^ 1) * (treeMonomial 0 l * treeMonomial 2 r) +
      (1 * n ^ 2) * (treeMonomial 0 l * treeMonomial 0 r)
  | 7 => (2 * n ^ 0) * (treeMonomial 5 l * treeMonomial 0 r) +
      (1 * n ^ 0) * (treeMonomial 7 l * treeMonomial 0 r) +
      (6 * n ^ 0) * (treeMonomial 3 l * treeMonomial 1 r) +
      (1 * n ^ 0) * (treeMonomial 3 l * treeMonomial 2 r) +
      (5 * n ^ 1) * (treeMonomial 3 l * treeMonomial 0 r) +
      (2 * n ^ 0) * (treeMonomial 4 l * treeMonomial 1 r) +
      (2 * n ^ 1) * (treeMonomial 4 l * treeMonomial 0 r) +
      (6 * n ^ 0) * (treeMonomial 1 l * treeMonomial 3 r) +
      (2 * n ^ 0) * (treeMonomial 1 l * treeMonomial 4 r) +
      (10 * n ^ 1) * (treeMonomial 1 l * treeMonomial 1 r) +
      (2 * n ^ 1) * (treeMonomial 1 l * treeMonomial 2 r) +
      (4 * n ^ 2) * (treeMonomial 1 l * treeMonomial 0 r) +
      (1 * n ^ 0) * (treeMonomial 2 l * treeMonomial 3 r) +
      (2 * n ^ 1) * (treeMonomial 2 l * treeMonomial 1 r) +
      (1 * n ^ 2) * (treeMonomial 2 l * treeMonomial 0 r) +
      (2 * n ^ 0) * (treeMonomial 0 l * treeMonomial 5 r) +
      (1 * n ^ 0) * (treeMonomial 0 l * treeMonomial 7 r) +
      (5 * n ^ 1) * (treeMonomial 0 l * treeMonomial 3 r) +
      (2 * n ^ 1) * (treeMonomial 0 l * treeMonomial 4 r) +
      (4 * n ^ 2) * (treeMonomial 0 l * treeMonomial 1 r) +
      (1 * n ^ 2) * (treeMonomial 0 l * treeMonomial 2 r) +
      (1 * n ^ 3) * (treeMonomial 0 l * treeMonomial 0 r)
  | 8 => (1 * n ^ 0) * (treeMonomial 8 l * treeMonomial 0 r) +
      (4 * n ^ 0) * (treeMonomial 5 l * treeMonomial 1 r) +
      (4 * n ^ 1) * (treeMonomial 5 l * treeMonomial 0 r) +
      (6 * n ^ 0) * (treeMonomial 3 l * treeMonomial 3 r) +
      (12 * n ^ 1) * (treeMonomial 3 l * treeMonomial 1 r) +
      (6 * n ^ 2) * (treeMonomial 3 l * treeMonomial 0 r) +
      (4 * n ^ 0) * (treeMonomial 1 l * treeMonomial 5 r) +
      (12 * n ^ 1) * (treeMonomial 1 l * treeMonomial 3 r) +
      (12 * n ^ 2) * (treeMonomial 1 l * treeMonomial 1 r) +
      (4 * n ^ 3) * (treeMonomial 1 l * treeMonomial 0 r) +
      (1 * n ^ 0) * (treeMonomial 0 l * treeMonomial 8 r) +
      (4 * n ^ 1) * (treeMonomial 0 l * treeMonomial 5 r) +
      (6 * n ^ 2) * (treeMonomial 0 l * treeMonomial 3 r) +
      (4 * n ^ 3) * (treeMonomial 0 l * treeMonomial 1 r) +
      (1 * n ^ 4) * (treeMonomial 0 l * treeMonomial 0 r)
  | _ => 0

def candidate (j : Fin 9) : Sequence :=
  ![series00, series10, series01, series20, series11, series30,
    series02, series21, series40] j

end LeafVariance

namespace LeafVarianceChallenge
open LeafVariance Finset

theorem histories_are_trees (k : ℕ) :
    (treeHistories k).map Tree.depths = depthHistories k := by
  sorry

theorem history_leaf_count (k : ℕ) (xs : List ℚ) (h : xs ∈ depthHistories k) :
    xs.length = k + 1 := by
  sorry

theorem depthHistories_length (k : ℕ) : (depthHistories k).length = k.factorial := by
  sorry

theorem statistics_splitDepths (xs : List ℚ) :
    (splitDepths xs).map statistics = xs.map (updateStats (statistics xs)) := by
  sorry

theorem yule_normalized (k : ℕ) : yuleExpectation k (fun _ => 1) = 1 := by
  sorry

theorem yule_W (k : ℕ) :
    yuleMoment k varianceNumerator = 4 * jet0 1 k - 4 * jet0 2 k + 4 * jet1 2 k := by
  sorry

theorem yule_W2 (k : ℕ) :
    yuleMoment k (fun x => varianceNumerator x ^ 2) = yuleW2Jets k := by
  sorry

theorem yule_mean_closed (k : ℕ) : yuleActualMean k = yuleMean (k + 1) := by
  sorry

theorem yule_variance_closed (k : ℕ) :
    yuleActualVariance k = yuleVariance (k + 1) := by
  sorry

theorem planeTrees_complete (t : Tree) : t ∈ planeTrees t.leaves := by
  sorry

theorem mem_planeTrees_iff (n : ℕ) (t : Tree) :
    t ∈ planeTrees n ↔ t.leaves = n := by
  sorry

theorem planeTrees_nodup (n : ℕ) : (planeTrees n).Nodup := by
  sorry

theorem planeTrees_count (n : ℕ) (hn : 1 ≤ n) :
    ((planeTrees n).length : ℚ) = catalanWeight n := by
  sorry

theorem treeS_fork (l r : Tree) :
    treeS (.fork l r) = treeS l + treeS r + ((l.leaves + r.leaves : ℕ) : ℚ) := by
  sorry

theorem treeQ_fork (l r : Tree) :
    treeQ (.fork l r) = treeQ l + treeQ r +
      2 * (treeS l + treeS r) + ((l.leaves + r.leaves : ℕ) : ℚ) := by
  sorry

theorem pdaSum_graft (n : ℕ) (f : Tree → ℚ) :
    pdaSum n f = leafSequence n * f .leaf +
      splitSum n (fun l r => f (.fork l r)) := by
  sorry

theorem rootPolynomial_expanded (j : Fin 9) (n : ℚ) (l r : Tree) :
    rootPolynomial j n l r = rootExpanded j n l r := by
  sorry

theorem candidate_recurrence (j : Fin 9) (n : ℕ) :
    candidate j n = (if j = 0 then leafSequence n else 0) + rootUpdate candidate j n := by
  sorry

theorem rawMoment_candidate (n : ℕ) (j : Fin 9) : rawMoment j n = candidate j n := by
  sorry

theorem kernel_convolution (r s : ℤ) (n : ℕ) :
    convolution (coeffKernel r) (coeffKernel s) n = coeffKernel (r + s) n := by
  sorry

theorem euler_kernel (r : ℤ) (n : ℕ) :
    euler (coeffKernel r) n =
      ((r : ℚ) / 2) * (coeffKernel (r + 2) n - coeffKernel r n) := by
  sorry

theorem pda_kernel_factor (r n : ℕ) (hr : 1 ≤ r) (hr' : r ≤ 11) (hn : 1 ≤ n) :
    coeffKernel (r : ℤ) n =
      catalanWeight n * pdaFactor r (n : ℚ) (pdaCentralRatio n) := by
  sorry

theorem pda_actual_mean_closed (n : ℕ) (hn : 1 ≤ n) :
    pdaActualMean n = pdaMeanClosed n := by
  sorry

theorem pda_actual_variance_closed (n : ℕ) (hn : 1 ≤ n) :
    pdaActualVariance n = pdaVarianceClosed n := by
  sorry

end LeafVarianceChallenge
