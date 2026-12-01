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

namespace OneSided

variable {α ι κ : Type*}

theorem clip_complete (D : α → α → ℝ) (T : Rooted α)
    (h : TwoFit D T 2) : OneFit (clipLower D) T 4 := by
  sorry

theorem guarded_interval (D : α → α → ℝ) (T : Rooted α)
    (η : ℝ) (h : OneFit (clipLower D) T (4 + η))
    (x y : α) (hd : 2 ≤ D x y) :
    D x y - 2 ≤ T.d x y ∧ T.d x y ≤ D x y + 2 + η := by
  sorry

theorem false_choice (T : Rooted α) (h x y : α) (η : ℝ)
    (hopp : 20 ≤ T.d x y)
    (hx : T.d h x ≤ 10 + η) (hy : T.d h y ≤ 10 + η) :
    (10 + T.rad h - η ≤ T.rad x ∧ T.rad h - η ≤ T.p h x) ∨
    (10 + T.rad h - η ≤ T.rad y ∧ T.rad h - η ≤ T.p h y) := by
  sorry

theorem propagate_small (T : Rooted α) (a b c : α) (s : ℝ)
    (h : T.p a b ≤ s) (hb : s < T.p a c) : T.p c b ≤ s := by
  sorry

theorem small_radius (T : Rooted α) (c x y : α) (η : ℝ)
    (hxy : T.p x y ≤ 2 * η)
    (hx : 11 - 3 * η ≤ T.rad x) (hy : 11 - 3 * η ≤ T.rad y)
    (hcx : T.d c x ≤ 11 + η) (hcy : T.d c y ≤ 11 + η) :
    T.rad c ≤ 8 * η := by
  sorry

theorem relaxed_sound (T : Rooted α) (hub : ι → α) (lit : ι → Bool → α)
    (cl : κ → Fin 3 → α) (F : κ → Fin 3 → ι × Bool) (η : ℝ)
    (hη : η < 1 / 8) (hdist : DistinctVars F)
    (H : Relaxed T hub lit cl F η) : Sat F := by
  sorry

theorem clipped_sound (D : α → α → ℝ) (T : Rooted α) (v : α)
    (hub : ι → α) (lit : ι → Bool → α) (cl : κ → Fin 3 → α)
    (F : κ → Fin 3 → ι × Bool) (η : ℝ)
    (hroot : T.rad v = 0) (hη : η < 1 / 8)
    (hdist : DistinctVars F) (E : Encodes D v hub lit cl F)
    (h : OneFit (clipLower D) T (4 + η)) : Sat F := by
  sorry

theorem gap_transfer (D : α → α → ℝ) (v : α)
    (hub : ι → α) (lit : ι → Bool → α) (cl : κ → Fin 3 → α)
    (F : κ → Fin 3 → ι × Bool) (hdist : DistinctVars F)
    (E : Encodes D v hub lit cl F)
    (source_complete : Sat F → ∃ T : Rooted α, T.rad v = 0 ∧ TwoFit D T 2) :
    (Sat F ↔ ∃ T : Rooted α, T.rad v = 0 ∧ OneFit (clipLower D) T 4) ∧
    (∀ (T : Rooted α) (η : ℝ), T.rad v = 0 → η < 1 / 8 →
      OneFit (clipLower D) T (4 + η) → Sat F) := by
  sorry

end OneSided
