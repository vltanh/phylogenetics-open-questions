module

public import BinetCounts.FibreDefs

@[expose] public section
namespace BinetCounts

open Finset

abbrev Series := List ℕ → ℕ

def convolution (f g : Series) : Series
  | [] => f [] * g []
  | i :: w => f [] * g (i :: w) + convolution (fun v => f (i :: v)) g w

def posPart (f : Series) : Series
  | [] => 0
  | i :: w => f (i :: w)

def walk (F H : ℕ → ℕ) : List ℕ → ℕ → ℕ
  | [], j => if j = 0 then 1 else 0
  | i :: w, j => H i * walk F H w (j+1) + F i * ∑ k ∈ range (j+1), walk F H w k

def continuation (F H : ℕ → ℕ) (j : ℕ) : Series := fun w => walk F H w j

def highCount (F H : ℕ → ℕ) : Series
  | [] => 0
  | i :: w => H i * walk F H w 0

def lowCount (F H : ℕ → ℕ) : Series
  | [] => 0
  | [i] => F i
  | i :: j :: w => H i * walk F H (j :: w) 0

def unitWord : Series
  | [] => 1
  | _ :: _ => 0

end BinetCounts
