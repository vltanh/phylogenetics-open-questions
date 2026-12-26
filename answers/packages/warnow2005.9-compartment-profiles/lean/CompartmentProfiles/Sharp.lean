module
public import CompartmentProfiles.Obstruction

@[expose] public noncomputable section

open scoped BigOperators Topology
open CompartmentProfiles CompartmentProfiles.Tree Finset

namespace CompartmentProfilesProof

/-- `obstruction` The represented topologies give an exact additive list of size three to the power k. -/
theorem additive_list_upper {k : ℕ} (hk : 0 < k) :
    Fintype.card (Association k) = 3^k ∧
    ∀ x : ExternalWord k, additiveEnvelope (fun _ => blockFloor k) representedCosts x =
      (blockEnvelope x:ℝ) := by
  refine ⟨by simp [Association], fun x => ?_⟩
  have he (a : Association k) :
      addClause (blockFloor k) (representedCosts a) x = (externalProfile a x:ℝ) := by
    rw [external_profile hk]
    unfold addClause addSites representedCosts wordPenalty
    rw [Fintype.sum_prod_type]
    push_cast
    rfl
  obtain ⟨a,ha⟩ := min_at (fun a => externalProfile a x)
  change blockEnvelope x = externalProfile a x at ha
  apply le_antisymm
  · exact (min_le_at _ a).trans_eq ((he a).trans (by rw [ha]))
  · refine le_min_at _ fun b => ?_
    rw [he]
    exact Nat.cast_le.mpr (min_le_at _ b)

lemma extremes {k : ℕ} (hk : 0 < k) :
    blockEnvelope (fun _ : BlockSite k => false) = blockFloor k ∧
    blockEnvelope (fun _ : BlockSite k => true) = blockFloor k + 2*k := by
  have he : excess (fun _ => true) = 2 := by decide
  have hz : excess (fun _ => false) = 0 := by decide
  simp [block_factorization hk,he,hz,mul_comm]

lemma sum_extremes {k : ℕ} (c : ℝ) (u : BlockSite k → Bool → ℝ) :
    (∑ t : Fin 3, addClause c u (indicatorWord (fun _ => t))) =
      addClause c u (fun _ => true) + 2*addClause c u (fun _ => false) := by
  have h (j : BlockSite k) :
      (∑ t : Fin 3, u j (indicatorWord (fun _ => t) j)) = u j true + 2*u j false := by
    have hh (q : Fin 3) (f : Bool → ℝ) :
        (∑ t : Fin 3, f (decide (q=t))) = f true + 2*f false := by
      fin_cases q <;> simp [Fin.sum_univ_succ] <;> ring
    exact hh j.2 (u j)
  unfold addClause addSites
  rw [sum_add_distrib,sum_comm]
  simp_rw [h]
  rw [sum_add_distrib,← mul_sum]
  simp
  ring

/-- `uniform` Every single additive profile has worst absolute error at least k over three. -/
theorem single_profile_lower {k : ℕ} (hk : 0 < k) (c : ℝ)
    (u : BlockSite k → Bool → ℝ) (ε : ℝ)
    (h : ∀ x, |addClause c u x - (blockEnvelope x:ℝ)| ≤ ε) :
    (k:ℝ)/3 ≤ ε := by
  have ht (t : Fin 3) : addClause c u (indicatorWord (fun _ => t)) ≤ blockFloor k + ε := by
    have hh := (abs_le.mp (h (indicatorWord fun _ => t))).2
    rw [(crossing_values hk _ (fun _ => 0)).1] at hh
    linarith
  have hs := sum_le_sum (s := univ) fun t _ => ht t
  rw [sum_extremes,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  have h1 := (abs_le.mp (h (fun _ => true))).1
  have h0 := (abs_le.mp (h (fun _ => false))).1
  rw [(extremes hk).1] at h0
  rw [(extremes hk).2] at h1
  push_cast at *
  linarith

lemma slope_error (v : Fin 3 → Bool) :
    |(∑ j : Fin 3, if v j then (2:ℝ)/3 else 0) - 1/3 - excess v| ≤ (1:ℝ)/3 := by
  have he : v = ![v 0,v 1,v 2] := by ext i; fin_cases i <;> rfl
  rw [he]
  generalize v 0 = a
  generalize v 1 = b
  generalize v 2 = c
  have hu : (univ : Finset (Fin 3)) = {0,1,2} := by decide
  cases a <;> cases b <;> cases c <;>
    norm_num [Fin.sum_univ_succ,excess,hu,Finset.filter_insert,Finset.filter_singleton]

/-- `uniform` Slope two thirds and a common offset attain the minimax error. -/
theorem single_profile_upper {k : ℕ} (hk : 0 < k) (x : ExternalWord k) :
    |addClause ((blockFloor k:ℝ) - k/3) (slopeTable k) x - (blockEnvelope x:ℝ)| ≤ (k:ℝ)/3 := by
  let f (i : Fin k) := (∑ j : Fin 3, if x (i,j) then (2:ℝ)/3 else 0) - 1/3 -
    excess (fun j => x (i,j))
  have he : |∑ i, f i| ≤ (k:ℝ)/3 :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => (1:ℝ)/3)
      fun i _ => slope_error (fun j => x (i,j))).trans_eq (by simp; ring))
  rw [block_factorization hk]
  unfold addClause addSites slopeTable
  rw [Fintype.sum_prod_type]
  push_cast
  apply le_trans _ he
  apply le_of_eq
  congr 1
  simp only [f,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end CompartmentProfilesProof
