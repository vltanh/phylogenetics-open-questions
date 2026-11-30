module
public import Mathlib
@[expose] public section
namespace MultisetReconstruction

/-- Weighted 2- and 3-adic valuations of a positive path count. -/
def rankValue (n : ℕ) := n.factorization 2 + 2 * n.factorization 3

theorem rankValue_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    rankValue (m*n) = rankValue m + rankValue n := by
  simp only [rankValue,Nat.factorization_mul hm hn,Finsupp.add_apply]
  omega

inductive Visit where | junction | cycle | sameSide | differentSides
deriving DecidableEq, Repr

def Visit.count : Visit → ℕ | .junction => 1 | .cycle => 2 | .sameSide => 3 | .differentSides => 4
def Visit.rank : Visit → ℕ | .junction => 0 | .cycle => 1 | .sameSide | .differentSides => 2

theorem rankValue_local (v : Visit) : rankValue v.count = v.rank := by
  cases v <;> norm_num [rankValue,Visit.count,Visit.rank,Nat.factorization]

theorem rankValue_path (v : List Visit) :
    rankValue (v.map Visit.count).prod = (v.map Visit.rank).sum := by
  induction v with
  | nil => simp [rankValue]
  | cons a l ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons]
    rw [rankValue_mul,rankValue_local,ih]
    · cases a <;> decide
    · clear ih
      have pos : 0 < (l.map Visit.count).prod := by
        induction l with
        | nil => decide
        | cons v vs hv => exact Nat.mul_pos (by cases v <;> decide) hv
      omega

abbrev Rank := Fin 3
/-- Destination rank and number of inserted two-port blobs. -/
abbrev Run := Rank × ℕ

def weight (a : Rank) (s : Run) : ℕ := a.val + s.1.val + 4*s.2

def decodeStep (a : Rank) (w : ℕ) : ℕ × ℕ :=
  let k := (w+4-a.val)%4
  (k,(w-a.val-k)/4)

theorem decodeStep_weight (a : Rank) (s : Run) :
    decodeStep a (weight a s) = (s.1.val,s.2) := by
  have ha := a.isLt
  have hb := s.1.isLt
  simp only [decodeStep,weight,Prod.mk.injEq]
  omega

def weighted (a : Rank) : List Run → List ℕ
  | [] => []
  | x::xs => weight a x :: weighted x.1 xs

def recoverPath (a : Rank) : List ℕ → Option (List Run)
  | [] => some []
  | w::ws =>
    let b := decodeStep a w
    if h : b.1 < 3 then
      (recoverPath ⟨b.1,h⟩ ws).map ((⟨b.1,h⟩,b.2) :: ·)
    else none

theorem recoverPath_weighted (a : Rank) (ss : List Run) :
    recoverPath a (weighted a ss) = some ss := by
  induction ss generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [weighted,recoverPath,decodeStep_weight,x.1.isLt,↓reduceDIte]
    simp only [ih,Option.map_some]

def lastRank (a : Rank) : List Run → Rank | [] => a | x::xs => lastRank x.1 xs

/-- Doubling node ranks assigns a length to each incoming/outgoing incident
edge pair; endpoints supply the two uncancelled terms. -/
theorem additivity (a : Rank) (l : List Run) :
    (weighted a l).sum + (lastRank a l).val =
      a.val + 2*(l.map (fun x=>x.1.val)).sum + 4*(l.map Prod.snd).sum := by
  induction l generalizing a with
  | nil => simp [weighted,lastRank]
  | cons x xs ih =>
    simp only [weighted,lastRank,List.sum_cons,List.map_cons,weight]
    have eq := ih x.1
    omega

theorem rankMetric (l : List Run) (endZero : (lastRank 0 l).val = 0) :
    (weighted 0 l).sum = 2*((l.map (fun x=>x.1.val)).sum + 2*(l.map Prod.snd).sum) := by
  have h := additivity 0 l
  rw [endZero] at h
  simp only [Fin.val_zero,Nat.zero_add,Nat.add_zero] at h
  omega

theorem zero_weight (a : Rank) (e : Run) : weight a e = 0 ↔ a.val=0 ∧ e.1.val=0 ∧ e.2=0 := by
  unfold weight
  omega

end MultisetReconstruction
