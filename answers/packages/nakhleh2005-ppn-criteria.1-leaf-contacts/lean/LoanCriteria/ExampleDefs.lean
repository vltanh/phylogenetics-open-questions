module

public import LoanCriteria.GridDefs

@[expose] public section

namespace LoanCriteria

abbrev Side := Finset (Fin 6)

def SplitSystem (P : Side → Prop) : Prop :=
  ∀ U V, P U → P V → U ⊆ V ∨ V ⊆ U ∨ Disjoint U V

def CutCost (P : Side → Prop) (X : Side) (n : ℕ) : Prop :=
  (n = 0 ↔ P X) ∧ (n = 1 → ∃ U V, P U ∧ P V ∧
    ∀ i, i ∈ X ↔ ¬ (i ∈ U ↔ i ∈ V))

def patA : Side := {1,5}
def patB : Side := {1,3,4}
def patC : Side := {2,3}
def patD : Side := {1,3,5}

def positive (x : ℕ) : ℕ := if x = 0 then 0 else 1

def weightedBad (a b c d : ℕ) : ℕ :=
  2 * positive a + 5 * positive b + 6 * positive c + 2 * positive d

def labels (i : Fin 4) : Side := ![patA,patB,patC,patD] i

def geneticSix (t : Fin 3) : Fin 11 → Fin 11 :=
  ![![10,6,7,7,8,6,9,8,9,10,10],
    ![10,6,7,7,6,8,9,8,9,10,10],
    ![10,6,8,6,7,8,7,9,9,10,10]] t

def datesSix (t : Fin 3) (x : Fin 11) : ℕ :=
  if x.val < 6 then 4 else if x = 10 then 0 else if x = 9 then 1
  else if x = 6 then 3 else if (x = 7) ↔ (t = 2) then 2 else 3

def colorsSix (t : Fin 3) (i : Fin 4) (x : Fin 11) : Bool :=
  if h : x.val < 6 then decide ((⟨x.val,h⟩ : Fin 6) ∈ labels i)
  else decide (x ∈ (![![{6},{7,8},{7},{6}],![∅,{6},{7},∅],![∅,{6,7},∅,{6}]]
    : Fin 3 → Fin 4 → Finset (Fin 11)) t i)

def contactsSix (t : Fin 3) : Finset (Fin 11 × Fin 11) :=
  ![{(0,2),(1,3)},{(1,3),(1,5)},{(2,3),(1,5)}] t

def historySix (t : Fin 3) (i : Fin 4) (x : Fin 11) : Fin 11 :=
  let a := geneticSix t x
  match t, i, x with
  | 0, 1, 1 => 3
  | 0, 1, 2 => 0
  | 0, 3, 3 => 1
  | 1, 0, 1 => 5
  | 1, 1, 3 => 1
  | 1, 3, 3 => 1
  | 1, 3, 5 => 1
  | 2, 0, 1 => 5
  | 2, 2, 3 => 2
  | 2, 3, 5 => 1
  | _, _, _ => a

def loansSix (t : Fin 3) : Fin 4 → ℕ :=
  ![![0,2,0,1],![1,1,0,2],![1,0,1,1]] t

def startsSix (t : Fin 3) (i : Fin 4) (x : Fin 11) : Prop :=
  x = 10 ∨ colorsSix t i (historySix t i x) ≠ colorsSix t i x

def validSix (t : Fin 3) (i : Fin 4) : Prop :=
  (∀ x, historySix t i x ≠ geneticSix t x →
    datesSix t (historySix t i x) = datesSix t x ∧
    historySix t i (historySix t i x) = geneticSix t (historySix t i x) ∧
    colorsSix t i (historySix t i x) = colorsSix t i x ∧
    ((x,historySix t i x) ∈ contactsSix t ∨ (historySix t i x,x) ∈ contactsSix t)) ∧
  (∀ x y, startsSix t i x → startsSix t i y → colorsSix t i x = colorsSix t i y → x = y) ∧
  (Finset.univ.filter (fun x => historySix t i x ≠ geneticSix t x)).card = loansSix t i

end LoanCriteria
