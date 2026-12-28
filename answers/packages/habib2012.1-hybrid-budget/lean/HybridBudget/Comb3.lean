module

public import HybridBudget.BoardProof

set_option autoImplicit false

@[expose] public section

namespace HybridBudget

open Finset Relation

namespace Boards

def board3 : Board 3 24 where
  parent v :=
    match v.val with
    | 0 => (0,0)
    | 1 => (0,0)
    | 2 => (0,0)
    | 3 => (1,1)
    | 4 => (1,1)
    | 5 => (2,2)
    | 6 => (2,2)
    | 7 => (3,3)
    | 8 => (4,4)
    | 9 => (5,5)
    | 10 => (6,6)
    | 11 => (4,6)
    | 12 => (11,11)
    | 13 => (12,12)
    | 14 => (12,12)
    | 15 => (13,13)
    | 16 => (14,14)
    | 17 => (3,13)
    | 18 => (5,14)
    | 19 => (17,17)
    | 20 => (18,18)
    | 21 => (19,19)
    | 22 => (20,20)
    | 23 => (19,20)
    | _ => (23,23)
  tip i p :=
    match 3*i.val + p.val with
    | 0 => 7
    | 1 => 8
    | 2 => 21
    | 3 => 9
    | 4 => 10
    | 5 => 22
    | 6 => 15
    | 7 => 16
    | _ => 24

def pairs3 (i : Fin 3) (s : Fin 3) : Paint 24 :=
  match 3*i.val + s.val with
  | 0 => (4,2881808)
  | 1 => (3,2752648)
  | 2 => (1,410)
  | 3 => (6,5635136)
  | 4 => (5,5505568)
  | 5 => (2,1636)
  | 6 => (14,30752768)
  | 7 => (13,27959296)
  | _ => (12,126976)

def groups3 (i j : Fin 3) : Paint 24 :=
  match 3*i.val + j.val with
  | 0 => (0,0)
  | 1 => (1,2752922)
  | 2 => (1,2752922)
  | 3 => (2,5506660)
  | 4 => (0,0)
  | 5 => (2,5506660)
  | 6 => (12,30797824)
  | 7 => (12,28045312)
  | _ => (0,0)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma safe3 : Safe board3 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma design3 : Design board3 pairs3 groups3 (1,28047770) (12,30797824) := by decide +kernel

lemma cost3 {X : Finset ℕ} {T : Table} {A : Fin 3 → Group} (h : Comb X T A) :
    Feasible X T 4 4 :=
  board_suffices h safe3 design3

end Boards

end HybridBudget
