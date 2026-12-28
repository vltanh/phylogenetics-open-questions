module

public import ThinBinets.GapData

set_option autoImplicit false

@[expose] public section

namespace ThinBinets
noncomputable section
open scoped Classical
open Finset Function

variable {F X Y : Type}

def reverseLabel (c : Fin 3) : Fin 3 :=
  if c = 1 then 2 else if c = 2 then 1 else 0

def atom (r : X → ℕ) (x y : X) (c : Fin 3) : Reward X :=
  let req := if r x < r y then (x,y,c) else (y,x,reverseLabel c)
  fun u v d => if (u,v,d) = req then 1 else 0

def Triangular (r : X → ℕ) (w : Reward X) :=
  ∀ x y, (∀ c, 0 ≤ w x y c) ∧ (∑ c, w x y c) ≤ 1 ∧
    (r x < r y ∨ ∀ c, w x y c = 0)

def liftWeight (Y : Type) (w : Reward X) : Reward (X × Y) := fun u v => w u.1 v.1

abbrev Cloud (F : Type) := F × F

def bit (m : F → Option (Fin 3)) (c : Fin 3) (z : F) : ℝ :=
  if m z = some c then 1 else 0

def density [Fintype F] (m : F → Option (Fin 3)) (c : Fin 3) :=
  (∑ z, bit m c z) / FieldSize F

def rounded [Fintype F] (w : Fin 3 → ℝ) (m : F → Option (Fin 3)) :=
  ∀ c, |density m c - w c| ≤ 1 / FieldSize F ∧ (w c = 0 → ∀ z, m z ≠ some c)

def crossKey [Field F] (u v : Cloud F) := line u v.1 + v.2

abbrev Paint (X F : Type) := X → X → F → Option (Fin 3)

def blow [Field F] (m : Paint X F) : Reward (X × Cloud F) :=
  fun x y c => bit (m x.1 y.1) c (crossKey x.2 y.2)

def SparseSet (w : Reward X) :=
  (∀ x y c, w x y c = 0 ∨ w x y c = 1) ∧
  (∀ x y, (∑ c, w x y c) + (∑ c, w y x c) ≤ 1) ∧
  (∀ x c, w x x c = 0)

def boardScore [Fintype X] (w : Reward X) (k : ℕ) (f g : X → ℕ) :=
  ∑ x, ∑ y, w x y (flat k f g x y)

def cells [Fintype X] {k : ℕ} (f g : X → ℕ)
    (h : ∀ r : X → ℕ, ∀ x, block k r x < k) (x : X) : Board k :=
  (⟨block k f x,h f x⟩,⟨block k g x,h g x⟩)

def errorRate (δ : ℝ) (F : Type) [Fintype F] := δ + 1 / FieldSize F

def price (k : ℕ) (δ : ℝ) (X F : Type) [Fintype X] [Fintype F] :=
  FieldSize X ^ 2 * ((k:ℝ)^4 * errorRate δ F + 4 / (k:ℝ))

def mix {I : Type} [Fintype I] (p : Law I) (f : I → Reward X) : Reward X :=
  fun x y c => p.mean fun i => f i x y c

def thirds : Law (Fin 3) where
  wt _ := 1 / 3
  pos _ := by norm_num
  one := by norm_num

def tripleWeight (r : X → ℕ) (x y z : X) :=
  mix thirds fun i => if i = 0 then atom r x y 0 else
    if i = 1 then atom r x z 1 else atom r y z 1

def compiled {M J : Type} [Fintype M] [Fintype J]
    (r : X → ℕ) (B : Batch M X J) (p : Probe M) : Reward X :=
  mix B.law fun j => mix p.law fun t =>
    tripleWeight r (B.tuple j t.1) (B.tuple j t.2.1) (B.tuple j t.2.2)

end
end ThinBinets
