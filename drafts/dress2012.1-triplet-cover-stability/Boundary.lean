module

public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic

/-! A missing cord prevents any uniform full-distance modulus over alternative topologies. -/
@[expose] public section
namespace TripletStability.Boundary

variable {X : Type*} [DecidableEq X]

/-- A unit edge split contributes one exactly when it separates the two taxa. -/
def cut (C : Finset X) (a b : X) : ℝ := if (a∈C ↔ b∈C) then 0 else 1

/-- Reference tree: all pendant lengths two and all internal lengths t. -/
def reference (T : Finset (Finset X)) (t : ℝ) (a b : X) :=
  (4:ℝ) + t * ∑ C ∈ T, cut C a b

/-- Rival tree: shorten the two pendants in the new cherry by one and introduce its
unit attaching edge. The formula is evaluated on distinct labels. -/
def rival (u v a b : X) : ℝ :=
  4 - (if a ∈ ({u,v}:Finset X) then 1 else 0) -
    (if b ∈ ({u,v}:Finset X) then 1 else 0) + cut {u,v} a b

theorem rival_value {u v a b : X} (ab : a≠b) :
    rival u v a b = if (a=u ∧ b=v) ∨ (a=v ∧ b=u) then 2 else 4 := by
  simp only [rival,cut,Finset.mem_insert,Finset.mem_singleton]
  split_ifs <;> grind

theorem no_uniform_modulus (T : Finset (Finset X)) (E : X → X → Prop) (u v : X) (uv : u≠v)
    (free : ∀ a b, E a b → a≠b ∧ ¬((a=u ∧ b=v) ∨ (a=v ∧ b=u)))
    (ε : ℝ) (positive : 0<ε) :
    ∃ t : ℝ, 0<t ∧ (∀ a b, E a b → |reference T t a b-rival u v a b| ≤ ε) ∧
      2 ≤ |reference T t u v-rival u v u v| := by
  let t := ε/(T.card+1)
  have pos : 0<t := by dsimp [t]; positivity
  have bound (a b : X) : 0 ≤ ∑ C ∈ T, cut C a b ∧ ∑ C ∈ T, cut C a b ≤ T.card := by
    constructor
    · apply Finset.sum_nonneg; intro C _; unfold cut; split <;> norm_num
    · calc _ ≤ ∑ _C ∈ T, (1:ℝ) := Finset.sum_le_sum (fun C _ => by unfold cut; split <;> norm_num)
           _ = _ := by simp
  refine ⟨t,pos,?_,?_⟩
  · intro a b h
    obtain ⟨ab,missing⟩ := free _ _ h
    rw [rival_value ab,ite_eq_right missing,reference]
    have obs := bound a b
    have err := mul_le_mul_of_nonneg_left obs.2 pos.le
    have hr : t*(T.card+1) = ε := by dsimp [t]; field_simp
    rw [show (4:ℝ)+t*(∑ C ∈ T, cut C a b)-4 = t*∑ C ∈ T, cut C a b by ring,
      abs_of_nonneg (mul_nonneg pos.le obs.1)]
    linarith
  · rw [rival_value uv,ite_eq_left (Or.inl ⟨rfl,rfl⟩),reference]
    have h := mul_nonneg pos.le (bound u v).1
    linarith [le_abs_self ((4:ℝ)+t*(∑ C ∈ T, cut C u v)-2)]

end TripletStability.Boundary
