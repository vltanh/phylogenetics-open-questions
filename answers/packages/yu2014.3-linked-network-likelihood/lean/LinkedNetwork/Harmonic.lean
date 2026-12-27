module

public import LinkedNetwork.Root

set_option autoImplicit false

@[expose] public section

namespace LinkedNetwork
noncomputable section
open Finset
open scoped Classical

open Filter Topology

variable {n b : ℕ}

lemma agreement {D : Scheme n b} {S : State n} {a c : ℝ}
    (h : ∀ k, |a-c| ≤ residual D k + residual D k) : a = c := by
  have u := (Proof.absorption D 0 S).2
  have e := ge_of_tendsto' (u.add u) h
  rw [add_zero] at e
  exact sub_eq_zero.mp (abs_nonpos_iff.mp e)

/-- `thm:harmonic` The exact ancestral score is the unique unit solution of the first-step equations with observed boundary data. -/
theorem Proof.harmonic {n b : ℕ} (D : Scheme n b) (Y : Data n) (F : State n → ℝ) :
    F = infinity D Y ↔ (unitPay F ∧ root D F = F ∧
      ∀ S, ¬unfinished S → F S = observed Y S) := by
  constructor
  · rintro rfl
    refine ⟨(Proof.ancestral D Y 0).1,?_,?_⟩
    · funext S
      have ht := (Proof.absorption D 0 S).2
      have e := ht.add (ht.comp (tendsto_add_atTop_nat 1))
      rw [add_zero] at e
      apply sub_eq_zero.mp
      apply abs_nonpos_iff.mp
      apply ge_of_tendsto' e
      intro k
      have h := Proof.ancestral D Y k
      have a := (Proof.contract (root_law D) h.1 h.2).2 S
      have c := (Proof.ancestral D Y (k+1)).2 S
      rw [abs_sub_comm] at c
      simp only [steps] at c
      exact (abs_sub_le _ _ _).trans (add_le_add a c)
    · intro S hs
      have h := bracket D Y 0 S
      simp only [steps,id_eq,lower,pending,hs,ite_false,add_zero] at h
      exact le_antisymm h.2 h.1
  · rintro ⟨hu,hK,hf⟩
    have a : ∀ S, lower Y S ≤ F S ∧ F S ≤ lower Y S + pending S := by
      intro S
      by_cases h : unfinished S
      · simp only [lower, pending,h,ite_true,zero_add]
        exact hu S
      · simp [lower, pending,h,hf S h]
    have h : ∀ k, steps (root D) k F = F := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => simp only [steps, ih, hK]
    funext S
    apply agreement (D := D) (S := S)
    intro k
    have ht := (root_law D).iter k
    have hl := ht.mono (F := lower Y) (G := F) (fun S => (a S).1) S
    have hr := ht.mono (F := F) (G := fun x => lower Y x + pending x) (fun x => (a x).2) S
    rw [h] at hl
    rw [h,ht.add] at hr
    obtain ⟨lo,hi⟩ := bracket D Y k S
    have g := (Proof.absorption D k S).1
    have d := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (pow_nonneg (survival_nonneg D) k)
    change 0 ≤ residual D k at d
    exact abs_le.mpr ⟨by linarith,by linarith⟩

end
end LinkedNetwork
