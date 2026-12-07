module

public import PairDistanceConcordance.Defs

public section

open scoped BigOperators
open PairDistanceConcordance

namespace PairDistanceConcordanceChallenge

variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T]

omit [Nonempty T] in
theorem replacement_identity {g : ℕ} (hg : 2 ≤ g) (d : T → T → ℕ)
    (diag : ∀ t, d t t = 0) (n : Counts T g) (r : ℕ) :
    iidDistance d (historicalFreq n) r =
      (((g : ℝ)-1)/g) * withoutReplacement d n r + (if r = 0 then (1 : ℝ) / (g : ℝ) else 0) := by
  classical
  have hg0 : (g : ℝ) ≠ 0 := by exact_mod_cast (by omega : g ≠ 0)
  have hg1 : (g : ℝ) - 1 ≠ 0 := by
    have hg' : (2 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  let x (t : T) : ℝ := (n.val t).val
  have hx : ∑ t : T, x t = g := by
    simpa only [x, Nat.cast_sum] using congrArg (fun m : ℕ => (m : ℝ)) n.property
  let raw (t u : T) : ℝ := if d t u = r then x t * x u else 0
  let self (t u : T) : ℝ := if t = u ∧ r = 0 then x t else 0
  have hterm (t u : T) :
      (if d t u = r then x t * (x u - (if t = u then 1 else 0)) else 0) =
        raw t u - self t u := by
    by_cases h : t = u
    · subst u
      by_cases hr : r = 0
      · subst r
        simp [raw, self, diag]
        ring
      · simp [raw, self, diag, hr, Ne.symm hr]
    · simp [raw, self, h]
  have hself : ∑ t : T, ∑ u : T, self t u = if r = 0 then (g : ℝ) else 0 := by
    by_cases hr : r = 0
    · simp [self, hr, hx]
    · simp [self, hr]
  have hiid : iidDistance d (historicalFreq n) r =
      (∑ t : T, ∑ u : T, raw t u) / ((g : ℝ) * g) := by
    unfold iidDistance
    simp only [Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => ?_
    by_cases h : d t u = r <;> simp [h, raw, x, historicalFreq, div_mul_div_comm]
  rw [hiid]
  change _ = _ * ((∑ t : T, ∑ u : T,
    if d t u = r then x t * (x u - (if t = u then 1 else 0)) else 0) / _) + _
  simp only [hterm, Finset.sum_sub_distrib, hself]
  split <;> field_simp <;> ring

theorem nearest_common_core {S : Type} [DecidableEq S] (F : SplitFamily S)
    (a b c : Finset S) (ha : a ∈ F.trees) (hb : b ∈ F.trees) (hc : c ∈ F.trees)
    (ab : halfRF a b = 1) (ac : halfRF a c = 1) (bc : halfRF b c = 1) : a ∩ b ⊆ c := by
  classical
  intro x hx
  by_contra hxc
  have hxa := (Finset.mem_inter.mp hx).1
  have hxb := (Finset.mem_inter.mp hx).2
  have singletonA : a \ c = {x} := by
    have hx' : x ∈ a \ c := Finset.mem_sdiff.mpr ⟨hxa, hxc⟩
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp ac
    have hxy : x = y := Finset.mem_singleton.mp (hy ▸ hx')
    simpa [hxy] using hy
  have singletonB : b \ c = {x} := by
    have hx' : x ∈ b \ c := Finset.mem_sdiff.mpr ⟨hxb, hxc⟩
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp bc
    have hxy : x = y := Finset.mem_singleton.mp (hy ▸ hx')
    simpa [hxy] using hy
  have hAC (y : S) (hy : y ∈ a) (hyn : y ∉ b) : y ∈ c := by
    by_contra hyc
    have hyx : y = x := Finset.mem_singleton.mp
      (singletonA ▸ Finset.mem_sdiff.mpr ⟨hy, hyc⟩)
    exact hyn (hyx ▸ hxb)
  have hBC (y : S) (hy : y ∈ b) (hyn : y ∉ a) : y ∈ c := by
    by_contra hyc
    have hyx : y = x := Finset.mem_singleton.mp
      (singletonB ▸ Finset.mem_sdiff.mpr ⟨hy, hyc⟩)
    exact hyn (hyx ▸ hxa)
  have hcross (y z : S) (hy : y ∈ a) (hz : z ∈ b) (hne : y ≠ z) :
      F.compat y z := by
    by_cases hya : y ∈ b
    · exact F.valid b hb y hya z hz hne
    by_cases hzb : z ∈ a
    · exact F.valid a ha y hy z hzb hne
    exact F.valid c hc y (hAC y hy hya) z (hBC z hz hzb) hne
  have hmax := F.maximal (a ∪ b) (by
    intro y hy z hz hne
    rcases Finset.mem_union.mp hy with hy | hy <;>
      rcases Finset.mem_union.mp hz with hz | hz
    · exact F.valid a ha y hy z hz hne
    · exact hcross y z hy hz hne
    · exact F.symm.symm z y (hcross z y hz hy hne.symm)
    · exact F.valid b hb y hy z hz hne)
  have hab' : (a \ b).card = 1 := ab
  rw [Finset.card_sdiff, Finset.inter_comm b a, F.fixedRank a ha] at hab'
  have habCard := Finset.card_union_add_card_inter a b
  rw [F.fixedRank a ha, F.fixedRank b hb] at habCard
  omega

theorem regular_triad_calibration (d : T → T → ℕ) (diag : ∀ t, d t t = 0)
    (F : Finset (Finset T)) (size : ∀ C ∈ F, C.card = 3)
    (dist : ∀ C ∈ F, ∀ t ∈ C, ∀ u ∈ C, t ≠ u → d t u = 1)
    (k : ℕ) (hk : 0 < k) (reg : ∀ t : T, (F.filter (fun C => t ∈ C)).card = k) :
    (∀ t : T, averageTriadMarginal F t = 1/(Fintype.card T : ℝ)) ∧
      ∀ r : ℕ, averageTriadDistance d F r = if r = 0 then 1/3 else if r = 1 then 2/3 else 0 := by
  classical
  have hloc (C : Finset T) : (∑ t : T, triadMass C t) = (C.card : ℝ) / 3 := by
    simp [triadMass, div_eq_mul_inv]
  have htot (t : T) : (∑ C ∈ F, triadMass C t) = (k : ℝ) / 3 := by
    simp [triadMass, ← Finset.sum_filter, reg, div_eq_mul_inv]
  have hdouble : (F.card : ℝ) = (Fintype.card T : ℝ) * ((k : ℝ) / 3) := by
    calc
      (F.card : ℝ) = ∑ C ∈ F, ∑ t : T, triadMass C t := by
        calc
          (F.card : ℝ) = ∑ _C ∈ F, (1 : ℝ) := by simp
          _ = _ := Finset.sum_congr rfl fun C hC => by rw [hloc, size C hC]; norm_num
      _ = _ := by rw [Finset.sum_comm]; simp [htot]
  have hT : (Fintype.card T : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hK : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hF : (F.card : ℝ) ≠ 0 := by rw [hdouble]; positivity
  have hsingle (C : Finset T) (hC : C ∈ F) (r : ℕ) :
      iidDistance d (triadMass C) r = if r = 0 then (1 : ℝ) / 3 else
        if r = 1 then (2 : ℝ) / 3 else 0 := by
    unfold iidDistance
    have inner (t : T) (ht : t ∈ C) :
        (∑ u : T, if d t u = r then triadMass C t * triadMass C u else 0) =
          if r = 0 then (1 : ℝ) / 9 else if r = 1 then (2 : ℝ) / 9 else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ C)]
      · rw [← Finset.sum_erase_add _ _ ht]
        have hcard : (C.erase t).card = 2 := by simp [Finset.card_erase_of_mem ht, size C hC]
        have terms :
            (∑ u ∈ C.erase t, if d t u = r then triadMass C t * triadMass C u else 0) =
              ∑ _u ∈ C.erase t, if r = 1 then (1 : ℝ) / 9 else 0 := by
          refine Finset.sum_congr rfl fun u hu => ?_
          obtain ⟨hne, hu⟩ := Finset.mem_erase.mp hu
          rw [dist C hC t ht u hu hne.symm]
          by_cases hr : r = 1 <;> norm_num [triadMass, ht, hu, hr, eq_comm]
        rw [terms, diag]
        by_cases hr0 : r = 0
        · subst r
          norm_num [triadMass, ht]
        by_cases hr1 : r = 1
        · subst r
          norm_num [hcard]
        simp [hr1, hr0, Ne.symm hr0]
      · intro u _ hu
        simp [triadMass, hu]
    rw [← Finset.sum_subset (Finset.subset_univ C)]
    · rw [Finset.sum_congr rfl (fun t ht => inner t ht)]
      by_cases hr0 : r = 0
      · simp [hr0, size C hC]
        norm_num
      by_cases hr1 : r = 1
      · simp [hr1, size C hC]
        norm_num
      simp [hr0, hr1]
    · intro t _ ht
      simp [triadMass, ht]
  constructor
  · intro t
    rw [averageTriadMarginal, htot, hdouble]
    field_simp
  · intro r
    unfold averageTriadDistance
    rw [Finset.sum_congr rfl (fun C hC => hsingle C hC r)]
    simp [div_eq_iff hF, mul_comm]

omit [DecidableEq T] [Nonempty T] in
theorem component_evidence {g k : ℕ} (w : Fin k → ℝ) (p : Fin k → T → ℝ)
    (L : Fin g → T → ℝ) :
    (∑ z : Cohort T g, (∑ c : Fin k, w c * ∏ i : Fin g, p c (z i)) *
       (∏ i : Fin g, L i (z i))) = mixtureEvidence w p L := by
  classical
  unfold mixtureEvidence
  simp only [Finset.sum_mul, ← Finset.prod_mul_distrib, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  exact (Fintype.prod_sum fun i t => p c t * L i t).symm

end PairDistanceConcordanceChallenge
