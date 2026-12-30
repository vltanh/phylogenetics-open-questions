module

public import OrientedBlocks.CycleSquare

set_option autoImplicit false

@[expose] public section

noncomputable section
namespace OrientedBlocks
open Finset
open scoped Classical
open Filter Topology

variable {σ : Type} {b : Parameters} {count : Mass} {m : ℕ}

theorem silent_range (hb : valid b) : 0 < bothSilent b ∧ bothSilent b < 1 := by
  have ht : ∀ x : ℝ, 0 < x → x < 1 → 0 < 1-x ∧ 1-x < 1 :=
    fun _ h h' => ⟨sub_pos.mpr h',by linarith⟩
  have hh {x y : ℝ} (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1) :
      0 < x*y ∧ x*y < 1 :=
    ⟨mul_pos hx.1 hy.1,(mul_le_of_le_one_right hx.1.le hy.2.le).trans_lt hx.2⟩
  obtain ⟨p,hp,u,hu⟩ := hb.1 0
  obtain ⟨r,hr,v,hv⟩ := hb.1 1
  exact hh (hh (hh (ht _ p hp) (ht _ r hr)) (ht _ u hu)) (ht _ v hv)

theorem geom_moment {q : ℝ} (hq : 0 ≤ q) (hl : q < 1) :
    Summable (fun n : ℕ => ((n+1 : ℕ) : ℝ) * q^n) := by
  have hn : ‖q‖ < 1 := by rwa [Real.norm_eq_abs,abs_of_nonneg hq]
  have h := (summable_pow_mul_geometric_of_norm_lt_one 1 hn).add
    (summable_geometric_of_lt_one hq hl)
  simpa [add_mul] using h

theorem count_derivative (hc : probabilityMass count) (hb : valid b) :
    Summable (fun n : ℕ => count (n+1) * ((n+1 : ℕ) : ℝ) * bothSilent b ^ n) := by
  have hf := silent_range hb
  have hcnt (n) : count n ≤ 1 :=
    (hc.2.1.le_tsum n (fun i _ => hc.1 i)).trans hc.2.2.le
  exact Summable.of_nonneg_of_le (fun n => mul_nonneg (mul_nonneg (hc.1 _) (by positivity))
    (pow_nonneg hf.1.le _)) (fun n => mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (by positivity) (hcnt _)) (pow_nonneg hf.1.le _))
    (geom_moment hf.1.le hf.2)

theorem shared_sum_count (hc : probabilityMass count) (hb : valid b) (m : ℕ) :
    HasSum (fun n => count n * sharedCoeff b m n) (sharedMass count b m) := by
  have hh := (count_derivative hc hb).hasSum.mul_left (sharedCycle b m)
  have h : HasSum (fun n => count (n+1)*sharedCoeff b m (n+1)) (sharedMass count b m) := by
    refine hh.congr_fun (fun n => ?_)
    simp only [sharedCoeff,Nat.add_sub_cancel]
    ring
  have hs := (summable_nat_add_iff 1 (f := fun n => count n*sharedCoeff b m n)).mp h.summable
  rw [hs.hasSum_iff,hs.tsum_eq_zero_add,h.tsum_eq]
  simp [sharedCoeff]

theorem shared_positive (hc : probabilityMass count) (hcount : ∃ n > 0, 0 < count n)
    (hb : valid b) (hm : minSupport b.deletion m) : 0 < sharedMass count b m := by
  obtain ⟨n,hn,h⟩ := hcount
  have hg : 0 < sharedCycle b m :=
    mul_pos (mul_pos (mul_pos (mul_pos (hb.1 0).1 (hb.1 1).1) hm.2.1)
      (sub_pos.mpr (hb.1 0).2.2.2)) (sub_pos.mpr (hb.1 1).2.2.2)
  have hs := shared_sum_count hc hb m
  have hp := (silent_range hb).1
  rw [←hs.tsum_eq]
  exact (mul_pos h (show 0 < sharedCoeff b m n by unfold sharedCoeff; positivity)).trans_le
    (hs.summable.le_tsum n fun i _ => mul_nonneg (hc.1 _) (by unfold sharedCoeff; positivity))
end OrientedBlocks
