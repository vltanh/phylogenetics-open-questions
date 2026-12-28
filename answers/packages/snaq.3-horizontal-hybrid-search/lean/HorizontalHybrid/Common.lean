module

public import HorizontalHybrid.Defs

set_option autoImplicit false

@[expose] public section

namespace HorizontalHybrid
noncomputable section
open Finset

abbrev QRow := Fin 3 → ℝ

def uniform : QRow := fun _ => 1 / 3

def mass (p : QRow) := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

def mix (w : ℝ) (p q : QRow) : QRow := fun i => w * p i + (1 - w) * q i

structure PairPool where
  n : ℕ
  bound : n ≤ 6
  resolution : Fin n → Fin 3

def PairPool.strike (a : PairPool) : QRow := fun i =>
  if a.n = 0 then 1 / 3 else
    (∑ k, if a.resolution k = i then (1 : ℝ) else 0) / (a.n : ℝ)

def PairPool.step (a : PairPool) (t : ℝ) (p : QRow) : QRow :=
  mix (Real.exp (-(a.n : ℝ) * t)) p a.strike

structure Exposure where
  left : PairPool
  right : PairPool
  split : ℝ
  valid : split ∈ Set.Icc (0 : ℝ) 1

def Exposure.step (a : Exposure) (t : ℝ) (p : QRow) : QRow :=
  a.left.step (a.split * t) (a.right.step ((1-a.split) * t) p)

abbrev Coin (r : ℕ) := Fin r × Fin 4
abbrev Route (r : ℕ) := Coin r → Bool
abbrev Schedule (K m r : ℕ) := Fin K → Route r → Fin m → Exposure

variable {K m r : ℕ}

def backward (z : Fin m → Exposure) (t : Fin m → ℝ) (es : List (Fin m)) : QRow :=
  es.foldr (fun i p => (z i).step (t i) p) uniform

def toss (g : Fin r → ℝ) (f : Route r → QRow) :
    List (Coin r) → Route r → QRow
  | [], b => f b
  | h :: hs, b => mix (g h.1)
      (toss g f hs (Function.update b h true))
      (toss g f hs (Function.update b h false))

def scheduledCF (z : Schedule K m r) (x : Parameters m r) : QuartetTable K :=
  fun q => toss x.inheritance
    (fun b => backward (z q b) x.length (List.finRange m))
    (univ : Finset (Coin r)).toList (fun _ => false)

end
end HorizontalHybrid
