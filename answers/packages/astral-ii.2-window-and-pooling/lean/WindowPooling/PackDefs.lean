module
public import WindowPooling.Defs

@[expose] public section
namespace WindowPooling
open Finset

def weight (g : Vote) (x : Category) : ℕ :=
  if x = 0 then 93 else if x = g.succ then 17 else 9

def wordWeight {L : ℕ} (g : Vote) (x : Fin L → Category) : ℕ :=
  ∏ s, weight g (x s)

def digitBase (N : ℕ) : ℕ := 6*(N+1)^2*128^N + 1

def stride (N : ℕ) : ℕ := 2*N+1

def monomial (K : ℕ) (i j k : Vote) (x : Category) : ℕ :=
  (1 + (if x = i.succ then 1 else 0) - (if x = k.succ then 1 else 0)) +
    K * (1 + (if x = j.succ then 1 else 0) - (if x = k.succ then 1 else 0))

def wordIndex {L : ℕ} (K : ℕ) (i j k : Vote) (x : Fin L → Category) : ℕ :=
  ∑ s, monomial K i j k (x s)

def sitePoly (B K : ℕ) (g i j k : Vote) : ℕ :=
  93 * B^(K+1) + weight g i.succ * B^(K+2) +
    weight g j.succ * B^(2*K+1) + weight g k.succ

def positivePowers (B N : ℕ) : ℕ := B*((B^N-1)/(B-1))

def tieUnits (u v : ℕ) : ℕ :=
  if u = 0 then (if v = 0 then 2 else 3) else (if v = 0 then 3 else 6)

def tiePoly (B K N : ℕ) : ℕ :=
  6*positivePowers B N * positivePowers (B^K) N +
    3*positivePowers B N + 3*positivePowers (B^K) N + 2

def packedWins (N M : ℕ) (g h i j k : Vote) : ℕ :=
  let L := N+M
  let B := digitBase L
  let K := stride L
  (sitePoly B K g i j k)^N * (sitePoly B K h i j k)^M *
    tiePoly B K L / B^((K+1)*L) % B

def mixedWin (N M : ℕ) (g h k : Vote) : ℚ :=
  ∑ x : Fin N → Category, ∑ y : Fin M → Category,
    sequenceMass g x * sequenceMass h y * voteMass (fun r => tally x r + tally y r) k

end WindowPooling
