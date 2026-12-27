module
public import CoverTransfer.Colour
public import CoverTransfer.Optimum
@[expose] public noncomputable section
namespace CoverTransfer
open Finset
open scoped Classical

theorem decision {V C : Type} [DecidableEq V] [DecidableEq C]
    [Fintype (Point V C)] [Fintype (Test V C)] (x y z : C → V × Bool)
    (occ : Point V C → List (Test V C × Bool))
    (listed : ∀ e i v, v ∈ tests x y z e → (e,i) ∈ occ v) :
    (∃ f, 1 + energy (tests x y z) occ f = 1) ↔ ∃ g, sat x y z g := by
  have t (e : Test V C) : (tests x y z e).Nonempty := by
    rcases e with a|⟨i,b⟩
    · simp [tests]
    cases b <;> simp [tests]
  simpa using (energyZero (tests x y z) occ listed t).trans (encode x y z)

theorem boundedLoss {V E : Type} [Fintype V] [Fintype E]
    (H : E → Finset V) (occ : V → List (E × Bool))
    (listed : ∀ e i v, v ∈ H e → (e,i) ∈ occ v)
    (nonempty : ∀ e, (H e).Nonempty) (B : ℕ) (pos : 1 ≤ B)
    (cap : ∀ v, incidence H v ≤ B) (γ : ℝ) (positive : 0 ≤ γ)
    (far : ∀ f, γ * Fintype.card E ≤ (losses H f : ℝ))
    (small : Fintype.card V ≤ 3*Fintype.card E)
    (f : V → E → Bool → Bool) :
    γ * (6 * ((Fintype.card V : ℝ) + Fintype.card E)) ≤
      24 * B * (energy H occ f : ℝ) := by
  obtain ⟨g,r,m,q⟩ := (exactEnergy H occ f nonempty).1
  have t := validOrder H occ f g r listed m
  have a := linearGap H _ t B pos cap γ positive far (24 * Fintype.card E) _
    le_rfl le_rfl
  rw [q] at a
  push_cast at a
  have b : (Fintype.card V:ℝ) ≤ 3*Fintype.card E := by exact_mod_cast small
  linarith only [a,mul_le_mul_of_nonneg_left b positive]

theorem augmented {X Y : Type} (u : X → ℕ) (v : Y → ℕ) (project : Y → X)
    (a : X) (b : Y) (extra : ℕ)
    (lower : ∀ x, u a ≤ u x)
    (upper : ∃ y, v y ≤ u a + extra)
    (back : ∀ y, u (project y) + extra ≤ v y)
    (best : ∀ y, v b ≤ v y) :
    v b = u a + extra ∧
    ∀ y, v y ≤ 2*v b → u (project y) ≤ 2*u a + extra := by
  obtain ⟨c,hc⟩ := upper
  have y := (best c).trans hc
  have lo := (Nat.add_le_add_left (lower (project b)) extra)
  have z := back b
  constructor
  · omega
  intro e approx
  have t := back e
  omega

theorem labelled {X Y L : Type} (u : X → ℕ) (v : L → Y → ℕ)
    (project : Y → X) (guess : X → L) (alg : L → Y)
    (a best : X) (lift : ∀ x, ∃ y, v (guess x) y ≤ u x)
    (back : ∀ l y, u (project y) ≤ v l y)
    (guarantee : ∀ l y, v l (alg l) ≤ 2*v l y)
    (chosen : ∀ l, u best ≤ u (project (alg l))) :
    u best ≤ 2*u a := by
  obtain ⟨y,t⟩ := lift a
  exact (chosen (guess a)).trans ((back _ _).trans
    ((guarantee _ y).trans (Nat.mul_le_mul_left _ t)))

theorem oneRun (s best n b : ℕ) (upper : s ≤ 2*(best+b)) (back : n ≤ s) :
    n ≤ 2*best + 2*b := by omega

end CoverTransfer
