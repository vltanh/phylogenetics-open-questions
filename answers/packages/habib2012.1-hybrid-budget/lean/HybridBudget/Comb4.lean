module

public import HybridBudget.BoardProof

set_option autoImplicit false

@[expose] public section

namespace HybridBudget

open Finset Relation

namespace Boards

def board4 : Board 4 32 where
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
    | 16 => (13,13)
    | 17 => (14,14)
    | 18 => (14,14)
    | 19 => (15,15)
    | 20 => (16,16)
    | 21 => (17,17)
    | 22 => (18,18)
    | 23 => (3,15)
    | 24 => (5,17)
    | 25 => (23,23)
    | 26 => (24,24)
    | 27 => (25,25)
    | 28 => (26,26)
    | 29 => (16,25)
    | 30 => (18,26)
    | 31 => (29,29)
    | _ => (30,30)
  tip i p :=
    match 3*i.val + p.val with
    | 0 => 7
    | 1 => 8
    | 2 => 27
    | 3 => 9
    | 4 => 10
    | 5 => 28
    | 6 => 19
    | 7 => 20
    | 8 => 31
    | 9 => 21
    | 10 => 22
    | _ => 32

def pairs4 (i : Fin 4) (s : Fin 3) : Paint 32 :=
  match 3*i.val + s.val with
  | 0 => (4,2868902160)
  | 1 => (3,176160904)
  | 2 => (1,410)
  | 3 => (6,5729418304)
  | 4 => (5,352322080)
  | 5 => (2,1636)
  | 6 => (16,2685468672)
  | 7 => (15,2861072384)
  | 8 => (13,1679360)
  | 9 => (18,5373165568)
  | 10 => (17,5723258880)
  | _ => (14,6701056)

def groups4 (i j : Fin 4) : Paint 32 :=
  match 4*i.val + j.val with
  | 0 => (0,0)
  | 1 => (1,176161178)
  | 2 => (1,176161178)
  | 3 => (1,176161178)
  | 4 => (2,352323172)
  | 5 => (0,0)
  | 6 => (2,352323172)
  | 7 => (2,352323172)
  | 8 => (13,2686033920)
  | 9 => (13,2686033920)
  | 10 => (0,0)
  | 11 => (13,2686033920)
  | 12 => (14,5375410176)
  | 13 => (14,5375410176)
  | 14 => (14,5375410176)
  | _ => (0,0)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma safe4 : Safe board4 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma design4 : Design board4 pairs4 groups4 (1,8237611418) (12,8061448192) := by decide +kernel

lemma cost4 {X : Finset ℕ} {T : Table} {A : Fin 4 → Group} (h : Comb X T A) :
    Feasible X T 5 5 :=
  board_suffices h safe4 design4

end Boards

end HybridBudget
