import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The clipped scalar recurrence and its finite stability certificate. -/
namespace FitchSupport

/-- All feasible delay splits, including slack. A split has positive child delays. -/
structure Split (r : ℕ) where
  left : ℕ
  right : ℕ
  left_pos : 0 < left
  right_pos : 0 < right
  budget : left + right ≤ r + 1

/-- A scalar solution specified by optimality inequalities and an attaining split. -/
structure Law (r : ℕ) (f : ℕ → ℕ) : Prop where
  initial : f 0 = 1
  upper : ∀ h > 0, ∀ d : Split r, f h ≤ f (h-d.left) + f (h-d.right)
  attain : ∀ h > 0, ∃ d : Split r, f h = f (h-d.left) + f (h-d.right)

private noncomputable def splitMin {r : ℕ} (hr : 0 < r) (g : Split r → ℕ) := by
  classical
  exact Nat.find (show ∃ k, ∃ d, k = g d from
    ⟨_, ⟨1,1,by omega,by omega,by omega⟩, rfl⟩)

private theorem splitMin_le {r} (hr : 0 < r) (g : Split r → ℕ) (d : Split r) :
    splitMin hr g ≤ g d := by
  classical
  exact Nat.find_min' _ ⟨d,rfl⟩

private theorem splitMin_eq {r} (hr : 0 < r) (g : Split r → ℕ) :
    ∃ d, splitMin hr g = g d := by
  classical
  unfold splitMin
  exact Nat.find_spec (p := fun k => ∃ d, k = g d) _

noncomputable def value (r : ℕ) (hr : 0 < r) (h : ℕ) : ℕ :=
  if h = 0 then 1 else splitMin hr (fun d =>
    value r hr (h-d.left) + value r hr (h-d.right))
termination_by h
decreasing_by all_goals first | have := d.left_pos; omega | have := d.right_pos; omega

theorem value_law {r} (hr : 0 < r) : Law r (value r hr) := by
  constructor
  · rw [value, if_pos rfl]
  · intro h hh d
    rw [value, if_neg (by omega)]
    exact splitMin_le hr _ d
  · intro h hh
    rw [value, if_neg (by omega)]
    exact splitMin_eq hr _

theorem Law.mono {r f} (L : Law r f) : Monotone f := by
  apply monotone_nat_of_le_succ
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨d,hd⟩ := L.attain (n+1) (by omega)
    cases n with
    | zero => simp [show 1-d.left = 0 by have := d.left_pos; omega,
                     show 1-d.right = 0 by have := d.right_pos; omega, L.initial] at hd ⊢
              omega
    | succ n =>
      rw [hd]
      apply (L.upper (n+1) (by omega) d).trans
      apply Nat.add_le_add
      all_goals
        first
        | have hp := d.left_pos
          by_cases h : n+1 < d.left
          · simp [show n+1-d.left=0 by omega, show n+1+1-d.left=0 by omega]
          · simpa only [show n+1+1-d.left=(n+1-d.left)+1 by omega] using ih (n+1-d.left) (by omega)
        | have hp := d.right_pos
          by_cases h : n+1 < d.right
          · simp [show n+1-d.right=0 by omega, show n+1+1-d.right=0 by omega]
          · simpa only [show n+1+1-d.right=(n+1-d.right)+1 by omega] using ih (n+1-d.right) (by omega)

def Central (p : ℕ) (f : ℕ → ℕ) (h : ℕ) : Prop := f h = f (h-p) + f (h-(p+1))

/-- A run of 2p central equalities proves the entire infinite tail. -/
theorem certify_tail {p N f} (hp : 0 < p) (hN : 0 < N) (L : Law (2*p) f)
    (window : ∀ h, N ≤ h → h < N+2*p → Central p f h) :
    ∀ h ≥ N, Central p f h := by
  intro h
  induction h using Nat.strong_induction_on with
  | h h ih =>
    intro hn
    by_cases hw : h < N+2*p
    · exact window h hn hw
    let cent : Split (2*p) := ⟨p,p+1,hp,by omega,by omega⟩
    unfold Central
    apply Nat.le_antisymm (L.upper h (by omega) cent)
    change f (h-p) + f (h-(p+1)) ≤ f h
    obtain ⟨d, hd⟩ := L.attain h (by omega)
    have db := d.budget
    have dl := d.left_pos
    have dr := d.right_pos
    have h₁ := L.upper (h-p) (by omega) d
    have h₂ := L.upper (h-(p+1)) (by omega) d
    have E₁ := ih (h-d.left) (by omega) (by omega)
    have E₂ := ih (h-d.right) (by omega) (by omega)
    unfold Central at E₁ E₂
    simp only [Nat.sub_sub, Nat.add_comm d.left, Nat.add_comm d.right] at E₁ E₂
    simp only [Nat.sub_sub] at h₁ h₂
    omega

end FitchSupport
