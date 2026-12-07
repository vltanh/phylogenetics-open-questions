module

public import BionjCherryGls.Defs

@[expose] public section

open scoped BigOperators

namespace BionjCherryGlsChallenge

private theorem pair_expansion {E : Type} [DecidableEq E] (s : Finset E) (rho : E → ℝ) :
    (∏ e ∈ s, rho e) - 1 = ∑ t ∈ s.powerset.erase ∅, ∏ e ∈ t, (rho e - 1) := by
  have h := Finset.prod_one_add (f := fun e => rho e - 1) s
  have hf (e : E) : 1 + (rho e - 1) = rho e := by ring
  simp only [hf] at h
  rw [h, ← Finset.sum_erase_add _ _ (Finset.empty_mem_powerset _)]
  simp

theorem shared_overlap_is_positive_definite {P E : Type} [Fintype P] [DecidableEq E]
    (paths : P → Finset E) (rho : E → ℝ)
    (strict : ∀ e, 1 < rho e) (privateSubset : distinguishes paths) :
    pd (overlap paths rho) := by
  classical
  intro v hv
  let all := Finset.univ.biUnion paths
  let supports := all.powerset.erase ∅
  let w := fun t : Finset E => ∏ e ∈ t, (rho e - 1)
  let value := fun (t : Finset E) (p : P) => if t ⊆ paths p then v p else 0
  have hpath (p : P) : paths p ⊆ all := by
    intro e he
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ p, he⟩
  have expand (p q : P) :
      v p * overlap paths rho p q * v q = ∑ t ∈ supports, w t * value t p * value t q := by
    rw [overlap, pair_expansion]
    simp only [Finset.mul_sum, Finset.sum_mul]
    calc
      _ = ∑ t ∈ (paths p ∩ paths q).powerset.erase ∅, w t * value t p * value t q := by
        apply Finset.sum_congr rfl
        intro t ht
        have h := Finset.mem_powerset.mp (Finset.mem_erase.mp ht).2
        simp only [value, if_pos (h.trans Finset.inter_subset_left),
          if_pos (h.trans Finset.inter_subset_right), w]
        ring
      _ = _ := by
        apply Finset.sum_subset
        · intro t ht
          rw [Finset.mem_erase, Finset.mem_powerset] at ht
          exact Finset.mem_erase.mpr ⟨ht.1,
            Finset.mem_powerset.mpr (ht.2.trans (Finset.inter_subset_left.trans (hpath p)))⟩
        · intro t ht hnot
          have hne := (Finset.mem_erase.mp ht).1
          have hpair : ¬(t ⊆ paths p ∧ t ⊆ paths q) := by
            rintro ⟨hl, hr⟩
            exact hnot (Finset.mem_erase.mpr ⟨hne, Finset.mem_powerset.mpr
              (fun _ he => Finset.mem_inter.mpr ⟨hl he, hr he⟩)⟩)
          by_cases hp : t ⊆ paths p
          · have hq : ¬ t ⊆ paths q := fun hq => hpair ⟨hp, hq⟩
            simp [value, hq]
          · simp [value, hp]
  have gram :
      bilinear (overlap paths rho) v v = ∑ t ∈ supports, w t * (∑ p, value t p)^2 := by
    simp only [bilinear, expand]
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := supports)]
    apply Finset.sum_congr rfl
    intro t _
    simp only [pow_two, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    ring
  obtain ⟨p, hp⟩ : ∃ p, v p ≠ 0 := by
    by_contra! hn
    exact hv (funext hn)
  obtain ⟨t, hne, hin, hprivate⟩ := privateSubset p
  have ht : t ∈ supports :=
    Finset.mem_erase.mpr ⟨Finset.ne_empty_iff_nonempty.mpr hne,
      Finset.mem_powerset.mpr (hin.trans (hpath p))⟩
  have hw (s : Finset E) : 0 < w s := Finset.prod_pos (fun e _ => sub_pos.mpr (strict e))
  have hone : (∑ q, value t q) = v p := by
    rw [Finset.sum_eq_single p]
    · simp [value, hin]
    · intro q _ hn
      simp [value, hprivate q hn]
    · simp
  rw [gram]
  refine Finset.sum_pos' (fun q _ => mul_nonneg (hw q).le (sq_nonneg _)) ⟨t, ht, ?_⟩
  rw [hone]
  exact mul_pos (hw t) (sq_pos_of_ne_zero hp)

end BionjCherryGlsChallenge
