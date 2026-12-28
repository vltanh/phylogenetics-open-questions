module

public import StickyStar.Spike

@[expose] public section
namespace StickyStar
open Finset
variable {X : Type*} [Fintype X] [DecidableEq X]

private theorem pair_frequency (a b : X) (h : a ≠ b) (t : Frame X) :
    (Fintype.card (Frame X) : ℝ) *
      (∑ σ : Equiv.Perm X, if σ (t 1) = a ∧ σ (t 2) = b then (1:ℝ) else 0) =
      (Fintype.card (Equiv.Perm X) : ℝ) * ((Fintype.card X - 2 : ℕ) : ℝ) := by
  classical
  let f := fun (_ : X) (i j : X) => if i = a ∧ j = b then (1:ℝ) else 0
  have count : tripleSum f = ((Fintype.card X - 2 : ℕ) : ℝ) := by
    let s := (univ.erase a).erase b
    have size : s.card = Fintype.card X - 2 := by
      unfold s
      rw [card_erase_of_mem (show b ∈ univ.erase a by simp [h.symm]),
        card_erase_of_mem (mem_univ _),card_univ]
      omega
    calc
      tripleSum f = ∑ r, if r ∈ s then (1:ℝ) else 0 := by
        apply sum_congr rfl
        intro r _
        rw [sum_eq_single a]
        · rw [sum_eq_single b]
          · simp [Active, f, s,h,and_comm]
          · intro j _ g
            simp [f,g]
          · simp
        · intro i _ g
          simp [f,g]
        · simp
      _ = _ := by rw [← sum_filter];simp [size]
  rw [← count,← sum_frames_eq_tripleSum]
  exact frame_orbit_count (fun u : Frame X => f (u 0) (u 1) (u 2)) t

theorem exact_spike [Nontrivial X] (t : Frame X) (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    orbitObjective (spike (t 1) (t 2) (-1)) (spike (t 1) (t 2) s) =
      1 + (2*s+s^2) * (2 * ((Fintype.card X - 2 : ℕ) : ℝ)) /
      (Fintype.card (Frame X) : ℝ) := by
  classical
  let a := t 1
  let b := t 2
  have ab : a ≠ b := (frame_active t).2.2
  have act (σ : Equiv.Perm X) :
      relabel σ (spike a b (-1)) = spike (σ a) (σ b) (-1) := by
    funext i j
    simp only [relabel, spike, Equiv.symm_apply_eq]
  have ha := pair_frequency a b ab t
  have hb := pair_frequency b a ab.symm t
  have ha' : 0 < (Fintype.card (Equiv.Perm X) : ℝ) := by positivity
  have nt : Nonempty (Frame X) := ⟨t⟩
  have ht : 0 < (Fintype.card (Frame X) : ℝ) := by positivity
  change orbitObjective (spike a b (-1)) (spike a b s) = _
  unfold orbitObjective
  simp_rw [act, spike_loss t a b _ _ ab (Equiv.injective _ |>.ne ab) s hs hs']
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one]
  dsimp only [a,b] at *
  field_simp
  linear_combination (2*s+s^2)*ha + (2*s+s^2)*hb

end StickyStar
