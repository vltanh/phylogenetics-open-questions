module
public import QuartetBootstrap.Defs
import Mathlib.Tactic

@[expose] public noncomputable section

namespace QuartetBootstrap

/-- A path from each internal node to a fixed tip determines all internal values
from the directed edge differences. The rank decreases along the chosen paths. -/
theorem rooted_design_injective {E I : Type} [Fintype I]
    (B : E → I → ℝ) (rank : I → ℕ)
    (hpath : ∀ i : I, ∃ e : E,
      (∀ x : I → ℝ, (∑ j, B e j * x j) = x i) ∨
      ∃ k : I, rank k < rank i ∧ ∀ x : I → ℝ, (∑ j, B e j * x j) = x i - x k) :
    Function.Injective (fun x : I → ℝ => fun e => ∑ i, B e i * x i) := by
  intro x y h
  funext i
  induction i using (measure rank).wf.induction with
  | h i ih =>
    obtain ⟨e, he⟩ := hpath i
    have hr : (∑ j, B e j * x j) = ∑ j, B e j * y j := congrFun h e
    rcases he with cleaf | ⟨k, hk, cnode⟩
    · rwa [cleaf, cleaf] at hr
    · rw [cnode, cnode, ih k hk] at hr
      simpa using hr

namespace Rooted

def design {E I : Type} [Fintype I] (B : E → I → ℝ) :
    (I → ℝ) →ₗ[ℝ] (E → ℝ) where
  toFun x e := ∑ i, B e i * x i
  map_add' x z := by
    funext e
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    funext e
    simp [Finset.mul_sum, mul_left_comm]

lemma dot {E I : Type} [Fintype E] [Fintype I] (B : E → I → ℝ)
    (w : E → ℝ) (z : I → ℝ) (v : E → ℝ) :
    (∑ i, z i * design (fun i e => B e i * w e) v i) =
      ∑ e, w e * (design B z e * v e) := by
  change (∑ i, z i * ∑ e, B e i * w e * v e) =
    ∑ e, w e * ((∑ i, B e i * z i) * v e)
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Rooted

/-- Weighted normal equations for a rooted fit have exactly one solution, which
strictly minimizes the residual sum of squares. -/
theorem rooted_normal_equations {E I : Type} [Fintype E] [Fintype I]
    (B : E → I → ℝ) (y w : E → ℝ) (hw : ∀ e, 0 < w e)
    (hB : Function.Injective (fun x : I → ℝ => fun e => ∑ i, B e i * x i)) :
    let A := fun (x : I → ℝ) (e : E) => ∑ i, B e i * x i
    let loss := fun (x : I → ℝ) => ∑ e, w e * (A x e - y e)^2
    let normal := fun (x : I → ℝ) => ∀ i, (∑ e, B e i * w e * (A x e - y e)) = 0
    ∃ x : I → ℝ, (∀ z, normal z ↔ z = x) ∧ (∀ z, z ≠ x → loss x < loss z) := by
  intro A loss normal
  let D := Rooted.design B
  let T := Rooted.design (fun i e => B e i * w e)
  let G := T.comp D
  have hD : Function.Injective D := hB
  have hpos (z : I → ℝ) (hz : z ≠ 0) : 0 < ∑ e, w e * (D z e * D z e) := by
    have hn : D z ≠ 0 := fun h => hz (hD (h.trans (map_zero D).symm))
    obtain ⟨e, he⟩ : ∃ e, D z e ≠ 0 := by
      by_contra! h
      exact hn (funext h)
    exact Finset.sum_pos' (fun f _ => mul_nonneg (hw f).le (mul_self_nonneg _))
      ⟨e, Finset.mem_univ _, mul_pos (hw e) (mul_self_pos.mpr he)⟩
  have hG : Function.Injective G := by
    refine (injective_iff_map_eq_zero G).2 ?_
    intro z hz
    by_contra hn
    have hp := hpos z hn
    rw [← Rooted.dot B w z (D z)] at hp
    change 0 < ∑ i, z i * G z i at hp
    simp [hz] at hp
  obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective.mp hG) (T y)
  refine ⟨x, ?_, ?_⟩
  · intro z
    change (∀ i, T (D z - y) i = (0 : I → ℝ) i) ↔ z = x
    rw [← funext_iff, map_sub, sub_eq_zero, ← hx]
    exact hG.eq_iff
  · intro z hz
    have hor : (∑ e, w e * (D (z - x) e * (D x - y) e)) = 0 := by
      rw [← Rooted.dot B w (z - x) (D x - y), map_sub]
      change (∑ i, (z - x) i * (G x - T y) i) = 0
      simp [hx]
    have hsq : loss z = loss x + (∑ e, w e * (D (z - x) e * D (z - x) e)) +
        2 * (∑ e, w e * (D (z - x) e * (D x - y) e)) := by
      change (∑ e, w e * (D z e - y e)^2) = (∑ e, w e * (D x e - y e)^2) + _ + _
      rw [map_sub]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Pi.sub_apply]
      exact Finset.sum_congr rfl fun e _ => by ring
    rw [hsq, hor, mul_zero, add_zero]
    exact lt_add_of_pos_right _ (hpos _ (sub_ne_zero.mpr hz))

end QuartetBootstrap
