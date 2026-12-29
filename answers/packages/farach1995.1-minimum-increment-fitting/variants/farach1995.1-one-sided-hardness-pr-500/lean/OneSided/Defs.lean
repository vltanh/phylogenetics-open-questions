import Mathlib

namespace OneSided

structure Rooted (α : Type*) where
  rad : α → ℝ
  p : α → α → ℝ
  psym : ∀ x y, p x y = p y x
  pnonneg : ∀ x y, 0 ≤ p x y
  ple : ∀ x y, p x y ≤ rad x
  pdiag : ∀ x, p x x = rad x
  chain : ∀ x y z, min (p x y) (p y z) ≤ p x z

def Rooted.d {α : Type*} (T : Rooted α) (x y : α) : ℝ :=
  T.rad x + T.rad y - 2 * T.p x y

def TwoFit {α : Type*} (D : α → α → ℝ) (T : Rooted α) (e : ℝ) : Prop :=
  ∀ x y, |T.d x y - D x y| ≤ e

def OneFit {α : Type*} (M : α → α → ℝ) (T : Rooted α) (w : ℝ) : Prop :=
  ∀ x y, M x y ≤ T.d x y ∧ T.d x y ≤ M x y + w

def clipLower {α : Type*} (D : α → α → ℝ) (x y : α) : ℝ :=
  max 0 (D x y - 2)

def Sat {ι κ : Type*} (F : κ → Fin 3 → ι × Bool) : Prop :=
  ∃ a : ι → Bool, ∀ c, ∃ k, (F c k).2 = a (F c k).1

def DistinctVars {ι κ : Type*} (F : κ → Fin 3 → ι × Bool) : Prop :=
  ∀ c j k, j ≠ k → (F c j).1 ≠ (F c k).1

def value {α ι κ : Type*} (F : κ → Fin 3 → ι × Bool)
    (lit : ι → Bool → α) (c : κ) (k : Fin 3) : α :=
  lit (F c k).1 (F c k).2

structure Relaxed {α ι κ : Type*} (T : Rooted α)
    (hub : ι → α) (lit : ι → Bool → α) (cl : κ → Fin 3 → α)
    (F : κ → Fin 3 → ι × Bool) (η : ℝ) : Prop where
  opposite : ∀ i, 20 ≤ T.d (lit i false) (lit i true)
  nearHub : ∀ i b, T.d (hub i) (lit i b) ≤ 10 + η
  nearRoot : ∀ i b, T.rad (lit i b) ≤ 11 + η
  hubs : ∀ i j, i ≠ j → 2 ≤ T.d (hub i) (hub j)
  clUpper : ∀ c j k, j ≠ k → T.d (cl c j) (value F lit c k) ≤ 11 + η
  clLower : ∀ c j k, j ≠ k → 2 ≤ T.d (cl c j) (cl c k)

structure Encodes {α ι κ : Type*} (D : α → α → ℝ) (v : α)
    (hub : ι → α) (lit : ι → Bool → α) (cl : κ → Fin 3 → α)
    (F : κ → Fin 3 → ι × Bool) : Prop where
  opposite : ∀ i, D (lit i false) (lit i true) = 22
  nearHub : ∀ i b, D (hub i) (lit i b) = 8
  nearRoot : ∀ i b, D v (lit i b) = 9
  hubs : ∀ i j, i ≠ j → D (hub i) (hub j) = 4
  clUpper : ∀ c j k, j ≠ k → D (cl c j) (value F lit c k) = 9
  clLower : ∀ c j k, j ≠ k → D (cl c j) (cl c k) = 4

end OneSided
