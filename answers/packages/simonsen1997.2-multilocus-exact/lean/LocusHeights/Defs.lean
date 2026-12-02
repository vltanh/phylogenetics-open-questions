import Mathlib

open scoped BigOperators

namespace LocusHeightsChallenge

noncomputable section

abbrev LocusSet (m : ℕ) := Finset (Fin m)
abbrev State (m : ℕ) := Multiset (LocusSet m)
abbrev Rates (m : ℕ) := Fin (m - 1) → ℝ

def projected {m : ℕ} (keep : LocusSet m) (s : State m) : State m :=
  (s.map (fun a => a ∩ keep)).filter (fun a => a.Nonempty)

def unresolved {m : ℕ} (s : State m) : LocusSet m :=
  Finset.univ.filter (fun i => 1 < (s.filter (fun a => i ∈ a)).card)

def compact {m : ℕ} (s : State m) : State m :=
  projected (unresolved s) s

def merge {m : ℕ} (s : State m) (a b : LocusSet m) : State m :=
  (a ∪ b) ::ₘ (s.erase a).erase b

def split {m : ℕ} (s : State m) (a left right : LocusSet m) : State m :=
  left ::ₘ right ::ₘ s.erase a

def mergerRate {m : ℕ} (s : State m) (a b : LocusSet m) : ℝ :=
  if a = b then ((Nat.choose (s.count a) 2 : ℕ) : ℝ)
  else (s.count a : ℝ) * (s.count b : ℝ) / 2

def eventList {m : ℕ} (rate : Rates m) (s : State m) : List (State m × ℝ) :=
  let visible := s.toFinset.toList
  let mergers := visible.flatMap (fun a => visible.map (fun b => (merge s a b, mergerRate s a b)))
  let recombinations := visible.flatMap (fun a =>
    (Finset.univ : Finset (Fin (m - 1))).toList.filterMap (fun cut =>
      let left := a.filter (fun i => i.val ≤ cut.val)
      let right := a.filter (fun i => cut.val < i.val)
      if left.Nonempty ∧ right.Nonempty then
        some (split s a left right, (s.count a : ℝ) * rate cut)
      else none))
  mergers ++ recombinations

def changeRate {m : ℕ} (rate : Rates m) (s : State m) (post : State m → State m)
    (outcome : State m) : ℝ :=
  ((eventList rate s).map (fun e => if post e.1 = outcome then e.2 else 0)).sum

def negativeMatrix {m k : ℕ} (rates : Rates m) (states : Fin k → State m) :
    Matrix (Fin k) (Fin k) ℝ :=
  fun i j =>
    (if i = j then ((eventList rates (states i)).map Prod.snd).sum else 0) -
      changeRate rates (states i) compact (states j)

def terminalRate {m k : ℕ} (rates : Rates m) (states : Fin k → State m) : Fin k → ℝ :=
  fun i => changeRate rates (states i) compact 0

def reward {m k : ℕ} (states : Fin k → State m) (locus : Fin m) : Fin k → ℝ :=
  fun i => if locus ∈ unresolved (states i) then 1 else 0

def rewardSystem {m k : ℕ} (rates : Rates m) (states : Fin k → State m) (z : Fin m → ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  negativeMatrix rates states + Matrix.diagonal (fun i => ∑ j, z j * reward states j i)

def powersBelow {m : ℕ} (powers : Fin m → ℕ) (i : Fin m) : Fin m → ℕ :=
  fun j => powers j - if j = i then 1 else 0

def momentVector {m k : ℕ} (a : Matrix (Fin k) (Fin k) ℝ) (states : Fin k → State m) :
    ℕ → (Fin m → ℕ) → (Fin k → ℝ)
  | 0, _ => fun _ => 1
  | order + 1, powers =>
    (a⁻¹).mulVec (fun j => ∑ i, (powers i : ℝ) * reward states i j *
      momentVector a states order (powersBelow powers i) j)

def maskLine (m code : ℕ) : LocusSet m :=
  Finset.univ.filter (fun i => code.testBit i.val)

def labeledState (m : ℕ) (codes : List ℕ) : State m :=
  (codes.map (maskLine m) : Multiset (LocusSet m))

def statesFromCodes (m : ℕ) (codes : List (List ℕ)) (i : Fin codes.length) : State m :=
  labeledState m (codes[i.val]?.getD [])

def pairFirstCodes : List (List ℕ) :=
  [[3,3], [1,2,3], [1,1,2,2]]

def tripleFirstCodes : List (List ℕ) :=
  [[7,7], [1,6,7], [3,4,7], [1,2,4,7], [1,1,6,6], [1,3,4,6],
   [3,3,4,4], [2,5,7], [1,1,2,4,6], [1,2,3,4,4], [3,5,6], [1,2,5,6],
   [2,3,4,5], [1,1,2,2,4,4], [1,2,2,4,5], [2,2,5,5]]

def pairA (r : ℝ) : Matrix (Fin pairFirstCodes.length) (Fin pairFirstCodes.length) ℝ :=
  negativeMatrix (fun _ => r) (statesFromCodes 2 pairFirstCodes)

def pairU (r : ℝ) : Fin pairFirstCodes.length → ℝ :=
  terminalRate (fun _ => r) (statesFromCodes 2 pairFirstCodes)

def pairDiagonal (r : ℝ) : ℝ := (((pairA r)⁻¹).mulVec (pairU r)) 0

def tripleRates (a b : ℝ) : Rates 3 := fun i => if i.val = 0 then a else b

def tripleDiagonal (a b : ℝ) : ℝ :=
  let states := statesFromCodes 3 tripleFirstCodes
  let matrix := negativeMatrix (tripleRates a b) states
  ((matrix⁻¹).mulVec (terminalRate (tripleRates a b) states)) 0

def firstPair (i : Fin 9) : Fin pairFirstCodes.length :=
  ⟨i.val / 3, by have h := i.isLt; change i.val / 3 < 3; omega⟩

def secondPair (i : Fin 9) : Fin pairFirstCodes.length :=
  ⟨i.val % 3, by change i.val % 3 < 3; omega⟩

def spatialMatrix (a b : ℝ) : Matrix (Fin 9) (Fin 9) ℝ :=
  fun i j =>
    (if secondPair i = secondPair j then pairA a (firstPair i) (firstPair j) else 0) +
    (if firstPair i = firstPair j then pairA b (secondPair i) (secondPair j) else 0) -
    (if i = j then 1 else 0)

def spatialDiagonal (a b : ℝ) : ℝ :=
  (((spatialMatrix a b)⁻¹).mulVec (fun i => pairU a (firstPair i) * pairU b (secondPair i))) 0

def evalSparse (terms : List (ℕ × ℕ × ℕ)) (a b : ℝ) : ℝ :=
  (terms.map (fun t => (t.2.2 : ℝ) * a ^ t.1 * b ^ t.2.1)).sum

def horner (coeffs : List ℕ) (x : ℝ) : ℝ :=
  coeffs.foldl (fun accum term => accum * x + (term : ℝ)) 0

end

end LocusHeightsChallenge
