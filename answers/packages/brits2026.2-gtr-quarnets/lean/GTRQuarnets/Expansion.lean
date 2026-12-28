module

public import GTRQuarnets.GTR
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace GTRQuarnets
open Finset

variable {X Y Ω : Type} [Fintype X] [Fintype Ω] {d : ℕ}
  {pi : X → ℝ} {phi psi : Mode d → X → ℝ}

/-- Expansion of a scalar functional in a stationary basis. -/
def Expands (pi : X → ℝ) (phi : Mode d → X → ℝ) (F : (X → ℝ) → ℝ) : Prop :=
  ∀ f, F f = ∑ i, coeff pi phi f i * F (phi i)

namespace Expands

variable {F G : (X → ℝ) → ℝ}

theorem eval (h : stationaryBasis pi phi) (x : X) :
    Expands pi phi (fun f => f x) := fun f => h.2.2.2.2 f x

theorem sum {U : Type} [Fintype U] {A : U → (X → ℝ) → ℝ}
    (h : ∀ u, Expands pi phi (A u)) :
    Expands pi phi (fun f => ∑ u, A u f) := by
  intro f
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i u => coeff pi phi f i * A u (phi i))]
  exact Finset.sum_congr rfl fun u _ => h u f

theorem mul (h : Expands pi phi F) (c : ℝ) : Expands pi phi (fun f => F f * c) := by
  intro f
  dsimp only
  rw [h f, sum_mul]
  exact sum_congr rfl fun _ _ => mul_assoc ..

theorem times (h : Expands pi phi F) (c : ℝ) : Expands pi phi (fun f => c * F f) := by
  intro f
  dsimp only
  rw [h f, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

theorem div (h : Expands pi phi F) (c : ℝ) : Expands pi phi (fun f => F f / c) := by
  simp only [div_eq_mul_inv]
  exact h.mul _

theorem extend (h : Expands pi phi F) (k : Expands pi phi G)
    (e : ∀ i, F (phi i) = G (phi i)) (f : X → ℝ) : F f = G f := by
  rw [h f, k f]
  simp only [e]

theorem transport (h : Expands pi phi F) (k : Expands pi phi G)
    (g : X → ℝ) (c : ℝ) (e : ∀ i, coeff pi phi g i ≠ 0 → F (phi i) = c * G (phi i)) :
    F g = c * G g := by
  rw [h g, k g, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases hx : coeff pi phi g i = 0
  · rw [hx, zero_mul, zero_mul, mul_zero]
  rw [e i hx, mul_left_comm]

theorem contraction (h : Expands pi phi F) (k : Expands pi psi G)
    {u v : Spectrum d}
    (same : ∀ i j, coeff pi phi (psi j) i ≠ 0 → u i = v j) :
    ∑ i, F (phi i) * G (phi i) / u i = ∑ j, F (psi j) * G (psi j) / v j := by
  have switch (i j : Mode d) : coeff pi psi (phi i) j = coeff pi phi (psi j) i := by
    unfold coeff
    exact sum_congr rfl fun _ _ => mul_right_comm ..
  calc
    _ = ∑ i, ∑ j, F (phi i) * (coeff pi psi (phi i) j * G (psi j)) / u i := by
      refine sum_congr rfl fun i _ => ?_
      rw [k]
      simp only [div_eq_mul_inv, mul_sum, sum_mul]
    _ = ∑ j, ∑ i, (coeff pi phi (psi j) i * F (phi i)) * G (psi j) / v j := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
      rw [switch]
      by_cases e : coeff pi phi (psi j) i = 0
      · simp [e]
      rw [same i j e]
      ring
    _ = _ := by
      refine sum_congr rfl fun j _ => ?_
      rw [h]
      simp only [div_eq_mul_inv, sum_mul]

end Expands

namespace Population
variable {S : Population X Y Ω}

theorem diagonal_of_paths (h : stationaryBasis pi phi) {K : Family X} {r : Channels d}
    (ke : ∀ t, K t = kernel pi phi (r.edge t).val) (m : ∀ a, S.marginal a pi)
    (paths : ∀ a b, a ≠ b → ∃ u : Route, S.fromPair pi a b (u.eval K)) :
    S.diagonal pi phi := by
  intro a b
  obtain ⟨u, hu⟩ : ∃ u : Arm d, S.fromPair pi a b (kernel pi phi u.val) := by
    by_cases e : a = b
    · subst b
      refine ⟨r.edge 0, ?_⟩
      intro f g
      have t (x : X) : act (kernel pi phi (r.edge 0).val) g x = g x := by
        simpa only [one_mul] using eigen_lift h (r.edge 0).val g 1 (fun i _ => r.empty i) x
      simpa only [t, mul_assoc] using (m a (fun x => f x * g x))
    obtain ⟨z,hz⟩ := paths a b e
    rw [z.spectrum ke] at hz
    exact ⟨z.arm r,hz⟩
  simpa only [pair_coefficient h u hu] using hu

theorem common_pair (h : stationaryBasis pi phi) (k : stationaryBasis pi psi)
    (g : S.diagonal pi phi) (f : S.diagonal pi psi) (i j : Mode d)
    (nz : coeff pi phi (psi j) i ≠ 0) :
    S.pair phi i = S.pair psi j := by
  funext a b
  have eq := pair_unique h.1 (g a b) (f a b)
  exact eigen_support h _ (psi j) _ (fun x => by rw [eq, act_mode k]) nz

def moment (S : Population X Y Ω) (a b c : Y) (f g h : X → ℝ) :=
  ∑ s, S.weight s * f (S.state a s) * g (S.state b s) * h (S.state c s)

def joint (S : Population X Y Ω) (a b c e : Y) (f g h l : X → ℝ) :=
  ∑ s, S.weight s * f (S.state a s) * g (S.state b s) * h (S.state c s) * l (S.state e s)

def product (pi f g h : X → ℝ) := ∑ x, pi x * f x * g x * h x

open Expands

variable (S) (h : stationaryBasis pi phi)

include h in
theorem moment_expands (a b c : Y) (f g : X → ℝ) :
    Expands pi phi (fun z => S.moment a b c z f g) ∧
    Expands pi phi (fun z => S.moment a b c f z g) ∧
    Expands pi phi (fun z => S.moment a b c f g z) := by
  unfold moment
  exact ⟨.sum fun _ => (((eval h _).times _).mul _).mul _,
    .sum fun _ => ((eval h _).times _).mul _, .sum fun _ => (eval h _).times _⟩

include h in
theorem joint_expands (a b c e : Y) (f g l : X → ℝ) :
    Expands pi phi (fun z => S.joint a b c e z f g l) ∧
    Expands pi phi (fun z => S.joint a b c e f z g l) ∧
    Expands pi phi (fun z => S.joint a b c e f g z l) ∧
    Expands pi phi (fun z => S.joint a b c e f g l z) := by
  unfold joint
  exact ⟨.sum fun _ => ((((eval h _).times _).mul _).mul _).mul _,
    .sum fun _ => (((eval h _).times _).mul _).mul _,
    .sum fun _ => ((eval h _).times _).mul _, .sum fun _ => (eval h _).times _⟩

include h in
theorem product_expands (f g : X → ℝ) :
    Expands pi phi (fun z => product pi z f g) ∧
    Expands pi phi (fun z => product pi f z g) ∧
    Expands pi phi (fun z => product pi f g z) := by
  unfold product
  exact ⟨.sum fun _ => (((eval h _).times _).mul _).mul _,
    .sum fun _ => ((eval h _).times _).mul _, .sum fun _ => (eval h _).times _⟩

end Population

end GTRQuarnets
